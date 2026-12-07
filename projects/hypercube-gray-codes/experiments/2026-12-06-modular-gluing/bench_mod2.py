#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Reproducible parity and state-space compression benchmark comparing exact 128-bit
frontier DP (`qfdp.cpp`, 4 bits/slot + Motzkin/Bell path-endpoint labels) against
2-bit-per-slot Cut-and-Count modulo 2 (`cc_mod2.cpp`) on hypercube cyclic and
involution quotients (M = 8, 16, 32) and 60 random holonomy multigraphs with
both odd and even cycle counts.
"""
from __future__ import annotations
import os
import random
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
GEN_DIR = os.path.join(HERE, "..", "2026-12-06-general-quotients")
PREP = os.path.join(GEN_DIR, "prep_gen.py")
QFDP = os.path.join(GEN_DIR, "qfdp")
CC_MOD2 = os.path.join(HERE, "cc_mod2")


def verify_random_odd_even(num_trials: int = 60, seed: int = 20261206) -> None:
    rng = random.Random(seed)
    odd_hits = 0
    even_hits = 0
    max_ratio = 0.0
    for trial in range(num_trials):
        M = rng.randint(10, 14)
        pairs = [(u, v) for u in range(M) for v in range(u + 1, M)]
        rng.shuffle(pairs)
        ed = []
        perm = list(range(M))
        rng.shuffle(perm)
        used = set()
        for i in range(M):
            u, v = min(perm[i], perm[(i + 1) % M]), max(perm[i], perm[(i + 1) % M])
            used.add((u, v))
            me, mo = (1, 0) if i > 0 else (0, 1)
            ed.append((u, v, me + mo, me - mo))
        for u, v in pairs[: M + rng.randint(4, M)]:
            if (u, v) in used:
                continue
            used.add((u, v))
            me = rng.randint(0, 2)
            mo = rng.randint(0, 2)
            if me == 0 and mo == 0:
                me = 1
            ed.append((u, v, me + mo, me - mo))
        jb = (
            f"5 1\nC rnd_{trial} 1 {M} {len(ed)} 2\n"
            + " ".join(f"{u} {v} {a} {b}" for u, v, a, b in ed)
            + "\n0\n0\n"
        )
        p1 = subprocess.run([QFDP], input=jb.encode(), capture_output=True, check=True)
        p2 = subprocess.run([CC_MOD2], input=jb.encode(), capture_output=True, check=True)
        ec = int(p1.stdout.decode().split()[3])
        mo_str = p2.stdout.decode().strip()
        mc = int(mo_str.split()[3])
        assert (ec & 1) == mc, f"Mismatch trial {trial}: exact={ec}, mod2={mc}"
        es = int(p1.stderr.decode().split("max_states=")[1].split()[0])
        ms = int(mo_str.split("states ")[1].rstrip(")"))
        if ms > 0:
            max_ratio = max(max_ratio, es / ms)
        if mc == 1:
            odd_hits += 1
        else:
            even_hits += 1
    print(
        f"=== Random Holonomy Multigraph Verification (seed={seed}) ===\n"
        f"  {num_trials}/{num_trials} exact parity matches (odd={odd_hits}, even={even_hits}), "
        f"max state compression = {max_ratio:.2f}x\n"
    )


def run_bench(title: str, args: list[str], filter_labels: set[str] | None = None) -> None:
    jobs_lines = subprocess.check_output([sys.executable, PREP] + args).decode().splitlines()
    c_jobs = []
    n = int(jobs_lines[0].split()[0])
    for i in range(1, len(jobs_lines), 4):
        if jobs_lines[i].startswith("C "):
            lbl = jobs_lines[i].split()[1]
            if filter_labels is None or lbl in filter_labels:
                c_jobs.append(jobs_lines[i : i + 4])
    inp = f"{n} {len(c_jobs)}\n" + "\n".join(l for jb in c_jobs for l in jb) + "\n"
    t0 = time.perf_counter()
    p1 = subprocess.run([QFDP], input=inp.encode(), capture_output=True, check=True)
    dt1 = time.perf_counter() - t0
    t0 = time.perf_counter()
    p2 = subprocess.run([CC_MOD2], input=inp.encode(), capture_output=True, check=True)
    dt2 = time.perf_counter() - t0
    print(f"=== {title} (qfdp {dt1:.3f}s vs cc_mod2 {dt2:.3f}s) ===")
    e_err = p1.stderr.decode().strip().splitlines()
    e_out = p1.stdout.decode().strip().splitlines()
    m_out = p2.stdout.decode().strip().splitlines()
    for ee, eo, mo in zip(e_err, e_out, m_out):
        ec = int(eo.split()[3])
        mc = int(mo.split()[3])
        assert (ec & 1) == mc, f"Parity mismatch: {eo} vs {mo}"
        ew = int(ee.split("active_width=")[1].split()[0])
        es = int(ee.split("max_states=")[1])
        mw = int(mo.split("width ")[1].split(",")[0])
        ms = int(mo.split("states ")[1].rstrip(")"))
        ratio = es / ms if ms > 0 else float("inf")
        lbl = eo.split()[1]
        print(
            f"  C {lbl:16s} | exact={ec:<18d} (w={ew:2d}, states={es:8d}) | "
            f"mod2={mc} (w={mw:2d}, states={ms:8d}) | compression={ratio:.2f}x"
        )
    print()


def main() -> None:
    verify_random_odd_even()
    run_bench("Q_5 Order-4 C-quotients (M=8)", ["cyclic", "5", "4"])
    run_bench("Q_6 Order-4 C-quotients (M=16)", ["cyclic", "6", "4"])
    run_bench("Q_7 Order-8 C-quotients (M=16)", ["cyclic", "7", "8"])
    # On M=32 involution quotient 1+1+1+1+1-1- of Q_6, cc_mod2 finishes in <1s (<9e5 states)
    # whereas exact 4-bit frontier DP requires >120s; verify against committed inv_n6.txt!
    jobs_lines = subprocess.check_output([sys.executable, PREP, "inv", "6"]).decode().splitlines()
    for i in range(1, len(jobs_lines), 4):
        if jobs_lines[i].startswith("C 1+1+1+1+1-1- "):
            inp = "6 1\n" + "\n".join(jobs_lines[i : i + 4]) + "\n"
            t0 = time.perf_counter()
            p2 = subprocess.run([CC_MOD2], input=inp.encode(), capture_output=True, check=True)
            dt2 = time.perf_counter() - t0
            mo = p2.stdout.decode().strip()
            mc = int(mo.split()[3])
            assert mc == (109675232256 & 1)
            print(f"=== Q_6 Involution M=32 Scaling Check (cc_mod2 {dt2:.3f}s vs qfdp >120s) ===")
            print(f"  {mo} [exact inv_n6.txt = 109675232256]")


if __name__ == "__main__":
    main()

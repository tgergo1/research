#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Bookkeeping for the counting jobs of prep4.py and prep2.py: identifiers, resumable runs
and completeness checks (see README.md, "Job identifiers").

A job is four lines of a jobs file (header, edges of the quotient multigraph with their
holonomy data, start set, end set). Its identifier is the first 16 hexadecimal digits of the
SHA-256 of these four lines, so two jobs with the same label and weight but different
quotients or endpoint sets have different identifiers.

  jobs.py ids JOBS                 print "index id kind label weight" for every job
  jobs.py split JOBS DIR           write DIR/job_XXX.in (the input of count4/fdp for job XXX)
  jobs.py fresh IN PROGRAM OUT     exit 0 if OUT is the recorded output of a run of PROGRAM on
                                   IN, that is, if the key file (OUT with extension .key)
                                   holds the SHA-256 of IN, PROGRAM and OUT; exit 1 otherwise
  jobs.py stamp IN PROGRAM OUT     write that key file after a successful run
  jobs.py collect JOBS DIR [EXT]   check that DIR holds, for every job and nothing else, one
                                   output DIR/job_XXX.EXT (default out) of one line whose
                                   kind, label and weight are those of the job, produced from
                                   that job's input (according to its key file, which must
                                   also match the output); print the outputs in job order with the
                                   identifier appended; exit 1 otherwise
  jobs.py check JOBS COUNTS        check that a counts file (one line per job, as committed)
                                   has the jobs in order: same number, same kind, label and
                                   weight, and the same identifier where a line carries one
"""
import glob
import hashlib
import os
import sys


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_jobs(fn):
    lines = open(fn).read().split("\n")
    n, k = map(int, lines[0].split())
    jobs = []
    for i in range(k):
        block = lines[1 + 4 * i:5 + 4 * i]
        assert len(block) == 4 and block[0], f"job {i} incomplete"
        head = block[0].split()
        jobs.append({
            "id": sha("\n".join(block).encode())[:16],
            "kind": head[0], "label": head[1], "weight": head[2],
            "input": f"{n} 1\n" + "\n".join(block) + "\n",
        })
    assert len(lines) == 1 + 4 * k or (len(lines) == 2 + 4 * k and lines[-1] == ""), \
        "trailing data after the last job"
    ids = [j["id"] for j in jobs]
    assert len(set(ids)) == len(ids), "two jobs are identical"
    return jobs


def fail(msg):
    print(f"jobs.py: {msg}", file=sys.stderr)
    sys.exit(1)


def main():
    cmd, args = sys.argv[1], sys.argv[2:]
    if cmd == "ids":
        for i, j in enumerate(read_jobs(args[0])):
            print(f"{i:03d}", j["id"], j["kind"], j["label"], j["weight"])
    elif cmd == "split":
        jobs, d = read_jobs(args[0]), args[1]
        os.makedirs(d, exist_ok=True)
        for i, j in enumerate(jobs):
            fn = os.path.join(d, f"job_{i:03d}.in")
            if not os.path.exists(fn) or open(fn).read() != j["input"]:
                with open(fn, "w") as f:
                    f.write(j["input"])
    elif cmd in ("fresh", "stamp"):
        if cmd == "fresh" and not all(os.path.exists(fn) for fn in args[:3]):
            sys.exit(1)
        key = " ".join(sha(open(fn, "rb").read()) for fn in args[:3])
        kfn = os.path.splitext(args[2])[0] + ".key"
        if cmd == "stamp":
            with open(kfn, "w") as f:
                f.write(key + "\n")
        else:
            ok = os.path.exists(kfn) and open(kfn).read().strip() == key
            sys.exit(0 if ok else 1)
    elif cmd == "collect":
        jobs, d = read_jobs(args[0]), args[1]
        ext = args[2] if len(args) > 2 else "out"
        present = sorted(glob.glob(os.path.join(d, f"job_*.{ext}")))
        expected = [os.path.join(d, f"job_{i:03d}.{ext}") for i in range(len(jobs))]
        extra = sorted(set(present) - set(expected))
        if extra:
            fail(f"outputs of unknown jobs: {extra}")
        out = []
        for i, (j, fn) in enumerate(zip(jobs, expected)):
            if not os.path.exists(fn) or not open(fn).read().strip():
                fail(f"job {i:03d} ({j['id']}) has no output")
            lines = [l for l in open(fn).read().split("\n") if l.strip()]
            if len(lines) != 1:
                fail(f"job {i:03d}: {len(lines)} output lines")
            f = lines[0].split()
            if f[:3] != [j["kind"], j["label"], j["weight"]]:
                fail(f"job {i:03d}: output {f[:3]} does not match the job")
            kfn = os.path.join(d, f"job_{i:03d}.key")
            key = open(kfn).read().split() if os.path.exists(kfn) else []
            if len(key) != 3 or key[0] != sha(j["input"].encode()) \
                    or key[2] != sha(open(fn, "rb").read()):
                fail(f"job {i:03d}: output not recorded as produced from this job's input")
            out.append(" ".join(f + [j["id"]]))
        print("\n".join(out))
    elif cmd == "check":
        jobs = read_jobs(args[0])
        rows = [l.split() for l in open(args[1]) if l.strip()]
        if len(rows) != len(jobs):
            fail(f"{len(rows)} lines for {len(jobs)} jobs")
        for i, (j, f) in enumerate(zip(jobs, rows)):
            if f[:3] != [j["kind"], j["label"], j["weight"]]:
                fail(f"line {i + 1}: {f[:3]} is not job {i:03d}")
            if len(f) > 4 and len(f[4]) == 16 and f[4] != j["id"]:
                fail(f"line {i + 1}: identifier {f[4]} is not that of job {i:03d} ({j['id']})")
        print(f"{args[1]}: {len(rows)} lines, one for each job, in order")
    else:
        fail(f"unknown command {cmd}")


if __name__ == "__main__":
    main()

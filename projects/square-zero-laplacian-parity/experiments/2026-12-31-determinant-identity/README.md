# Determinant identity for Hamiltonian path parity; first-order consequences of known theorems

- **Purpose:** supports the comparison with the literature in
  [`../../background.md`](../../background.md) (entries of 2026-12-31) and bears on R1 and R2.
- **Method:** (1) compares a direct count of Hamiltonian paths modulo 2 with the determinant
  identity stated in `check.py`, on random symmetric matrices over F_2 with random diagonal.
  (2) For random symmetric L with L² = 0 over F_2, computes the dimension of the space of
  symmetric zero-diagonal matrices P satisfying the linear conditions listed in `check.py`.
  (3) Tests the identity B·diag(B⁻¹) = diag(B) on random nonsingular symmetric matrices.
  (4) Tests intermediate claims of the alternative proof of R1 on random L of rank ⌊K/2⌋.
  (5), (6) Verify two explicit examples used in `background.md`.
- **Environment:** Python 3.13.18, NumPy 2.5.3.
- **Command:** `python3 check.py > output.txt`
- **Randomness:** seed 20261231 for both generators.
- **Results (run 2026-12-31):** [`output.txt`](output.txt). (1) No mismatch in 200 matrices with
  3 ≤ K ≤ 7. This is evidence for the identity, not a proof. (2) The dimension is positive in all
  84 samples (K = 6, 8), so these linear conditions alone do not imply R1. R1 does follow from the
  determinant identity by other means ([`../../proof.md`](../../proof.md#alternative-proof-of-r1)). (3) No mismatch in 200 matrices; the identity is proved in `background.md`.
  (4) All tested sums vanish (70 samples, 5 ≤ K ≤ 10); this supports the proof but does not replace it.
  (5) The GF(4) matrix satisfies the hypotheses and has path sum 1. (6) No pair satisfies any of the
  six conditions, and all path counts are even.
- **AI involvement:** [`../../ai-contributions.md#ai-4`](../../ai-contributions.md#ai-4) (items 1 to 3) and
  [`../../ai-contributions.md#ai-6`](../../ai-contributions.md#ai-6) (items 4 to 6).

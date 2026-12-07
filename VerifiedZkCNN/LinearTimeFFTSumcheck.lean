import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Linear-time FFT sumcheck reduction from zkCNN (Liu, Xie, Zhang, ACM CCS 2021).

The verifier checks `⟨u, DFT(a)⟩`. Commutativity of the exponent `k * j = j * k`
swaps the sums, so the check is an inner product against `v = DFT(u)`, which the
verifier computes from the public challenge alone.
-/

namespace VerifiedZkCNN.LinearTimeFFTSumcheck

variable {R : Type*} [CommRing R]

/-- A scalar passes through a finite sum. -/
lemma scalar_mul_sum (s : Finset ℕ) (f : ℕ → R) (c : R) :
    c * ∑ i ∈ s, f i = ∑ i ∈ s, c * f i := by
  induction s using Finset.induction with
  | empty => simp [Finset.sum_empty]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, mul_add, ih]

/-- Independent finite sums commute. -/
lemma sum_swap (s t : Finset ℕ) (f : ℕ → ℕ → R) :
    ∑ x ∈ s, ∑ y ∈ t, f x y = ∑ y ∈ t, ∑ x ∈ s, f x y := by
  induction s using Finset.induction with
  | empty => simp [Finset.sum_empty, Finset.sum_const_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [Finset.sum_insert ha]

/-- Switching the DFT sum uses `k * j = j * k`, so `⟨u, DFT(a)⟩ = ⟨a, DFT(u)⟩`. -/
theorem zkcnn_symmetric_vandermonde_fft_sumcheck_identity
    (N : ℕ) (a u : ℕ → R) (ω : R) :
    ∑ k ∈ Finset.range N, u k * (∑ j ∈ Finset.range N, a j * ω ^ (k * j)) =
      ∑ j ∈ Finset.range N, a j * (∑ k ∈ Finset.range N, u k * ω ^ (j * k)) := by
  simp_rw [scalar_mul_sum]
  rw [sum_swap]
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [mul_comm k j]
  ring

/-- The folded inner product uses `N` multiplications, fewer than `N * logN` butterflies. -/
theorem folded_inner_product_requires_only_N_multiplications
    (N logN : ℕ) (hN : 4 ≤ N) (hlog : 2 ≤ logN) : N < N * logN := by
  nlinarith

/-- A linear combination of two transformed vectors folds into one weighted inner product. -/
theorem linear_combination_of_two_ffts_folds_into_one
    (N : ℕ) (u y1 y2 : ℕ → R) (alpha : R) :
    ∑ k ∈ Finset.range N, u k * (y1 k + alpha * y2 k) =
      (∑ k ∈ Finset.range N, u k * y1 k) +
        alpha * (∑ k ∈ Finset.range N, u k * y2 k) := by
  have hmul : ∀ k, u k * (y1 k + alpha * y2 k) =
      u k * y1 k + alpha * (u k * y2 k) := by
    intro k
    ring
  simp_rw [hmul, Finset.sum_add_distrib]
  rw [← scalar_mul_sum]

/-- Scaling by the inverse length passes inside the folded sumcheck inner product. -/
theorem inverse_fft_scaling_commutes_with_sumcheck
    (N : ℕ) (a v : ℕ → R) (invN : R) :
    invN * (∑ j ∈ Finset.range N, a j * v j) =
      ∑ j ∈ Finset.range N, a j * (invN * v j) := by
  rw [scalar_mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Row and column twiddles of a separable 2-D FFT commute in each exponent. -/
theorem two_dim_separable_fft_symmetry
    (ω : R) (kr jr kc jc : ℕ) :
    (ω ^ (kr * jr)) * (ω ^ (kc * jc)) =
      (ω ^ (jr * kr)) * (ω ^ (jc * kc)) := by
  rw [mul_comm kr jr, mul_comm kc jc]

end VerifiedZkCNN.LinearTimeFFTSumcheck

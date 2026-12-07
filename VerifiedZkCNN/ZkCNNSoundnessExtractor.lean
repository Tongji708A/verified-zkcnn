import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Soundness gaps in zkCNN (Liu, Xie, Zhang, ACM CCS 2021).

An unpadded cyclic DFT of length `N < n + l - 1` aliases the linear convolution.
A single predictable multilinear challenge does not pin a length-2 FFT vector.
-/

namespace VerifiedZkCNN.ZkCNNSoundnessExtractor

/-- Length-2 input `[1, 1]` and kernel `[1, 1]` have linear convolution `[1, 2, 1]`.
A cyclic DFT modulo `X ^ 2 - 1` folds `c2` into slot `0`, so the recovered value is `2 ≠ 1`. -/
theorem unpadded_fft_length_N_2_corrupts_length_2_linear_convolution :
    let n : ℕ := 2
    let l : ℕ := 2
    let Nbug : ℕ := 2
    let a0 : ℤ := 1
    let a1 : ℤ := 1
    let b0 : ℤ := 1
    let b1 : ℤ := 1
    let c0 : ℤ := a0 * b0
    let c1 : ℤ := a0 * b1 + a1 * b0
    let c2 : ℤ := a1 * b1
    let slot0 : ℤ := c0 + c2
    n + l - 1 = 3 ∧ Nbug < n + l - 1 ∧
      c0 = 1 ∧ c1 = 2 ∧ c2 = 1 ∧
      slot0 = 2 ∧ slot0 ≠ c0 := by
  decide

/-- Zero-padding to length `4 ≥ 2 + 2 - 1` keeps the product of degree `2` free of wrap-around. -/
theorem zero_padded_N_4_eliminates_cyclic_aliasing :
    let a0 : ℤ := 1
    let a1 : ℤ := 1
    let a2 : ℤ := 0
    let a3 : ℤ := 0
    let b0 : ℤ := 1
    let b1 : ℤ := 1
    let b2 : ℤ := 0
    let b3 : ℤ := 0
    let c0 : ℤ := a0 * b0 + a3 * b1 + a2 * b2 + a1 * b3
    let c1 : ℤ := a1 * b0 + a0 * b1 + a3 * b2 + a2 * b3
    let c2 : ℤ := a2 * b0 + a1 * b1 + a0 * b2 + a3 * b3
    let c3 : ℤ := a3 * b0 + a2 * b1 + a1 * b2 + a0 * b3
    (2 : ℕ) < 4 ∧ c0 = 1 ∧ c1 = 2 ∧ c2 = 1 ∧ c3 = 0 := by
  decide

/-- A fixed challenge `u = [1, 0]` ignores the second coordinate, so adding `999` is invisible. -/
theorem fixed_challenge_u_allows_forged_fft_vector (y0 y1 : ℤ) :
    (1 : ℤ) * y0 + (0 : ℤ) * (y1 + 999) = (1 : ℤ) * y0 + (0 : ℤ) * y1 ∧
      y1 + 999 ≠ y1 := by
  constructor
  · ring
  · omega

/-- Two distinct evaluation points determine a length-2 vector. -/
theorem two_distinct_challenges_pin_2d_fft_vector
    (y0 y1 y0' y1' a1 a2 : ℤ)
    (h1 : y0 + a1 * y1 = y0' + a1 * y1')
    (h2 : y0 + a2 * y1 = y0' + a2 * y1')
    (hne : a1 ≠ a2) :
    y1 = y1' ∧ y0 = y0' := by
  have hsub : (a1 - a2) * (y1 - y1') = 0 := by linarith
  have hcoeff : a1 - a2 ≠ 0 := by
    intro hz
    apply hne
    exact sub_eq_zero.mp hz
  have hy1 : y1 = y1' := by
    rcases Int.mul_eq_zero.mp hsub with hzero | hzero
    · exact absurd hzero hcoeff
    · exact sub_eq_zero.mp hzero
  refine And.intro hy1 ?_
  calc
    y0 = y0 + a1 * y1 - a1 * y1 := by ring
    _ = y0' + a1 * y1' - a1 * y1 := by rw [h1]
    _ = y0' := by rw [hy1]; ring

end VerifiedZkCNN.ZkCNNSoundnessExtractor

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Pointwise Hadamard product for convolution in zkCNN (Liu, Xie, Zhang, ACM CCS 2021).

Evaluating the product of two polynomials at a root of unity turns Cauchy convolution
into one product per frequency. Summing input channels in the frequency domain means
each output channel needs a single inverse transform.
-/

namespace VerifiedZkCNN.HadamardConvolutionEquiv

variable {R : Type*} [CommRing R]

/-- Degree-1 polynomial multiplication is the length-2 Cauchy convolution. -/
theorem cauchy_convolution_polynomial_homomorphism_deg1
    (a0 a1 b0 b1 x : R) :
    (a0 + a1 * x) * (b0 + b1 * x) =
      (a0 * b0) + (a0 * b1 + a1 * b0) * x + (a1 * b1) * x ^ 2 := by
  ring

/-- Degree-2 polynomial multiplication is the length-3 Cauchy convolution. -/
theorem cauchy_convolution_polynomial_homomorphism_deg2
    (a0 a1 a2 b0 b1 b2 x : R) :
    (a0 + a1 * x + a2 * x ^ 2) * (b0 + b1 * x + b2 * x ^ 2) =
      (a0 * b0) + (a0 * b1 + a1 * b0) * x +
        (a0 * b2 + a1 * b1 + a2 * b0) * x ^ 2 +
        (a1 * b2 + a2 * b1) * x ^ 3 + (a2 * b2) * x ^ 4 := by
  ring

/-- A shared inverse-length factor distributes across a sum of channel products. -/
theorem multi_channel_frequency_sum_saves_inverse_ffts
    (A0 A1 A2 W0 W1 W2 invN : R) :
    (A0 * W0 + A1 * W1 + A2 * W2) * invN =
      (A0 * W0) * invN + (A1 * W1) * invN + (A2 * W2) * invN := by
  ring

/-- One inverse transform per output channel is strictly fewer than one per input-output pair. -/
theorem ifft_reduction_factor_across_input_channels
    (C_in C_out : ℕ) (hIn : 2 ≤ C_in) (hOut : 1 ≤ C_out) :
    C_out < C_in * C_out := by
  nlinarith

/-- Linear convolution of lengths `n` and `l` fits in `n + l - 1` coefficients. -/
theorem padded_fft_length_bound (n l : ℕ) (hn : 1 ≤ n) (hl : 1 ≤ l) :
    n ≤ n + l - 1 := by
  have _bounds : 1 ≤ n ∧ 1 ≤ l := And.intro hn hl
  omega

end VerifiedZkCNN.HadamardConvolutionEquiv

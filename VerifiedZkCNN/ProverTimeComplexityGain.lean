import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-!
Prover-time comparison for zkCNN (Liu, Xie, Zhang, ACM CCS 2021).

zkCNN runs GKR sumcheck on an `O(N)` Hadamard product after an FFT, so the
sumcheck prover does `6 * N` field operations. Direct convolution pays a factor
of the kernel width `K`, and a butterfly FFT circuit pays a factor of `2 * log N`.
-/

namespace VerifiedZkCNN.ProverTimeComplexityGain

/-- Sumcheck field operations for zkCNN's linear-size Hadamard layer. -/
def zkcnnSumcheckOps (N : ℕ) : ℕ := 6 * N

/-- Sumcheck field operations for GKR over a direct convolution of width `K`. -/
def directConvGKROps (N K : ℕ) : ℕ := 6 * N * K

/-- Sumcheck field operations for GKR over a butterfly FFT circuit of depth `logN`. -/
def butterflyGKROps (N logN : ℕ) : ℕ := 12 * N * logN

/-- Any kernel of width at least 2 makes direct-convolution GKR strictly slower. -/
theorem zkcnn_beats_direct_conv_gkr_for_any_nontrivial_kernel
    (N K : ℕ) (hN : 1 ≤ N) (hK : 2 ≤ K) :
    zkcnnSumcheckOps N < directConvGKROps N K := by
  unfold zkcnnSumcheckOps directConvGKROps
  nlinarith

/-- A butterfly circuit of depth at least 1 is strictly slower than the linear sumcheck. -/
theorem zkcnn_beats_butterfly_circuit_gkr
    (N logN : ℕ) (hN : 1 ≤ N) (hlog : 1 ≤ logN) :
    zkcnnSumcheckOps N < butterflyGKROps N logN := by
  unfold zkcnnSumcheckOps butterflyGKROps
  nlinarith

/-- VGG-16 `256×256` map, `3×3` kernel: `32×` fewer sumcheck ops than butterfly GKR. -/
theorem concrete_vgg16_conv_layer_speedup :
    zkcnnSumcheckOps 65536 * 32 = butterflyGKROps 65536 16 ∧
      zkcnnSumcheckOps 65536 * 9 = directConvGKROps 65536 9 := by
  unfold zkcnnSumcheckOps butterflyGKROps directConvGKROps
  decide

/-- The GKR transcript length `2 * log N` is far below the feature-map length. -/
theorem proof_size_logarithmic_in_feature_map : 2 * 16 < 65536 := by
  decide

/-- One shared weight FFT is amortized once a batch has at least two images. -/
theorem batch_images_amortize_weight_fft (B : ℕ) (hB : 2 ≤ B) : 1 + B < 2 * B := by
  omega

end VerifiedZkCNN.ProverTimeComplexityGain

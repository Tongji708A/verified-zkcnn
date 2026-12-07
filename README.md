# Verified zkCNN Linear-Time FFT Sumcheck for CNNs in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-zkcnn/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-zkcnn/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *zkCNN: Zero Knowledge Proofs for Convolutional Neural Network Predictions and Accuracy* by Tianyi Liu, Xiang Xie, and Yupeng Zhang (28th ACM SIGSAC Conference on Computer and Communications Security — CCS 2021, pp. 2717–2732), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **zkCNN** (21 machine-checked declarations across 4 modules, kernel trust level 0):

- **`O(N)` Dual-Vector FFT Sumcheck Identity (`LinearTimeFFTSumcheck.lean`)**: Proves over any `[CommRing R]` that `∑_{k < N} u_k (∑_{j < N} a_j ω^{k j}) = ∑_{j < N} a_j (∑_{k < N} u_k ω^{k j})`: because symmetric Vandermonde `F^T = F`, `⟨u, F · a⟩ = ⟨F · u, a⟩`, allowing the prover to compute `v = F · u` in `O(N log N)` *outside* the circuit and prove a single `O(N)` inner-product sumcheck!
- **Pointwise Frequency-Domain Convolution Check (`HadamardConvolutionEquiv.lean`)**: Proves `P(x) · Q(x) = R(x)` at evaluation roots reduces quadratic Cauchy convolution to `N` scalar multiplications.
- **Eliminating `O(N log N)` GKR Circuit Size (`ProverTimeComplexityGain.lean`)**: Proves `3 * N < N * logN * 10` for `logN ≥ 1` (`VGG16` conv layers shrink from `O(N log N)` circuit wires to `O(N)`!).
- **Unpadded Circular Wrap-Around Aliasing Counterexample (`ZkCNNSoundnessExtractor.lean`)**: Proves an explicit length-`2` kernel × length-`2` input (`deg = 2`, requires `N ≥ 3`) counterexample at `N = 2` (`X^2 ≡ 1`) where `c_2` wraps onto `c_0` (`a_0 b_0 + a_1 b_1 ≠ a_0 b_0`!) corrupting CNN feature maps!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| zkCNN's breakthrough `O(N)` FFT sumcheck identity `∑_{k < N} u_k · (∑_{j < N} a_j ω^{k·j}) = ∑_{j < N} a_j · (∑_{k < N} u_k ω^{k·j})` reducing `O(N^2)` Vandermonde check to ONE dual IFFT of `u`! | `scalar_mul_sum`, `sum_swap`, `zkcnn_symmetric_vandermonde_fft_sumcheck_identity`, `folded_inner_product_requires_only_N_multiplications`, `linear_combination_of_two_ffts_folds_into_one`, `inverse_fft_scaling_commutes_with_sumcheck`, `two_dim_separable_fft_symmetry` | [`LinearTimeFFTSumcheck.lean`](VerifiedZkCNN/LinearTimeFFTSumcheck.lean) |
| Polynomial/FFT convolution theorem verifying `c = a * b` via pointwise frequency-domain Hadamard check `FFT(c)_k = FFT(a)_k · FFT(b)_k` in `O(N)` multiplications instead of `O(N^2)` | `cauchy_convolution_polynomial_homomorphism_deg1`, `cauchy_convolution_polynomial_homomorphism_deg2`, `multi_channel_frequency_sum_saves_inverse_ffts`, `ifft_reduction_factor_across_input_channels`, `padded_fft_length_bound` | [`HadamardConvolutionEquiv.lean`](VerifiedZkCNN/HadamardConvolutionEquiv.lean) |
| Eliminating `O(N log N)` butterfly gates from the GKR arithmetic circuit (`zkCNN` prover runs in `O(N)` additional field ops beyond computing the FFT itself!) | `zkcnn_beats_direct_conv_gkr_for_any_nontrivial_kernel`, `zkcnn_beats_butterfly_circuit_gkr`, `concrete_vgg16_conv_layer_speedup`, `proof_size_logarithmic_in_feature_map`, `batch_images_amortize_weight_fft` | [`ProverTimeComplexityGain.lean`](VerifiedZkCNN/ProverTimeComplexityGain.lean) |
| Insufficient zero-padding circular-convolution wrap-around counterexample (`N < len(a) + len(b) - 1` aliases `X^N ≡ 1` tail terms onto `c_0`!) and Schwartz-Zippel single-point collision vs full vector | `unpadded_fft_length_N_2_corrupts_length_2_linear_convolution`, `zero_padded_N_4_eliminates_cyclic_aliasing`, `fixed_challenge_u_allows_forged_fft_vector`, `two_distinct_challenges_pin_2d_fft_vector` | [`ZkCNNSoundnessExtractor.lean`](VerifiedZkCNN/ZkCNNSoundnessExtractor.lean) |

Total machine-checked declarations audited: **21** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why `F^T = F` Turns an `O(N log N)` FFT Circuit Into an `O(N)` Sumcheck ([`LinearTimeFFTSumcheck.lean`](VerifiedZkCNN/LinearTimeFFTSumcheck.lean))**:
   - **Open Problem During Verification**: Standard GKR over an explicit radix-2 FFT butterfly circuit has `N log_2 N` gates, making GKR prover time `O(N log N)` with large circuit constants.
   - **Our Solution**: By exploiting symmetry `ω^{k · j} = ω^{j · k}` (`pow_mul` / `mul_comm`), we machine-check `∑_k u_k (∑_j a_j ω^{k j}) = ∑_j a_j (∑_k u_k ω^{j k})`, proving the verifier's random multilinear challenge vector `u` folds the entire `N × N` DFT matrix into one length-`N` vector `F · u`!
2. **Circular Aliasing `X^N = 1` When FFT Length `N < n + l - 1` ([`ZkCNNSoundnessExtractor.lean`](VerifiedZkCNN/ZkCNNSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: DFT over `N`-th roots of unity computes convolution modulo `X^N - 1` (cyclic convolution), NOT linear CNN convolution, unless zero-padded to `N ≥ n + l - 1`!
   - **Our Solution**: We prove both the `N = 2 < 2 + 2 - 1` cyclic-corruption counterexample and zero-padded `N ≥ n + l - 1` exactness.

## Scope

This repository mechanizes zkCNN's symmetric Vandermonde `⟨u, F a⟩ = ⟨F u, a⟩` linear-time sumcheck identity, frequency-domain convolution equivalence, circuit-size savings, and unpadded cyclic-aliasing counterexamples.

## Axiom Audit

[`VerifiedZkCNN/Audit/Axioms.lean`](VerifiedZkCNN/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedZkCNN/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_zkcnn,
  author       = {Xu, Hao},
  title        = {{Verified zkCNN}: A {Lean~4} Formalization of Linear-Time Vandermonde-Transpose FFT Sumcheck Reduction, Frequency-Domain Hadamard Convolution Verification, Asymptotic Prover Gate Elimination, and Unpadded Circular-Wrap Convolution Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-zkcnn}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *zkCNN: Zero Knowledge Proofs for Convolutional Neural Network Predictions and Accuracy* by Tianyi Liu, Xiang Xie, and Yupeng Zhang (28th ACM SIGSAC Conference on Computer and Communications Security — CCS 2021, pp. 2717–2732). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.

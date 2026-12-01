import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Process.Adapted
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

section

/-!
# Left Itô sums for the Brownian integrating-factor construction

The Gaussian Euler remainder has an exact centered second moment on each
time cell. Independence of future Brownian increments gives an exact
isometry for arbitrary square-integrable predictable grid weights. Over
uniform partitions this yields convergence in probability of the left sums
for the product of the Brownian exponential and an ordinary random primitive.
The final theorem specializes its drift to a scalar delayed term.
-/


/-! Pathwise quadrature for the ordinary drift of the integrating-factor construction. -/

namespace PHYS20911.Section32

open MeasureTheory Filter Set intervalIntegral
open scoped Topology

/-- In the product rule with an absolutely continuous factor, the drift sum
with right endpoint evaluation tends to the ordinary product integral. -/
theorem right_quadrature_tendsto {f g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (grid : ℕ → ℕ → ℝ) (start : ∀ n, grid n 0 = 0)
    (last : ∀ n, 0 < n → grid n n = T) (mono : ∀ n, Monotone (grid n))
    (mesh : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ k < n,
      grid n (k+1) - grid n k < δ) :
    Tendsto (fun n => ∑ k ∈ Finset.range n,
      f (grid n (k+1)) * ∫ s in grid n k..grid n (k+1), g s) atTop
      (𝓝 (∫ s in 0..T, f s * g s)) := by
  have UC := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hf)
  let A := ∫ s in 0..T, |g s|
  have hA : 0 ≤ A := integral_nonneg hT fun _ _ => abs_nonneg _
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let e := ε / (A+1)
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨δ,hδ,hU⟩ := UC e he
  have eventual := (eventually_gt_atTop (0:ℕ)).and (mesh δ hδ)
  rw [eventually_atTop] at eventual
  obtain ⟨N,hN⟩ := eventual
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨np,nmesh⟩ := hN n hn
  let t := grid n
  have hzero : t 0 = 0 := start n
  have hlast : t n = T := last n np
  have ht (k : ℕ) (hk : k < n) : uIcc (t k) (t (k+1)) ⊆ Icc 0 T := by
    rw [uIcc_of_le (mono n (Nat.le_succ k))]
    apply Icc_subset_Icc
    · rw [← hzero]; exact mono n (Nat.zero_le k)
    · rw [← hlast]; exact mono n hk
  have hgp (k : ℕ) (hk : k < n) : IntervalIntegrable g volume (t k) (t (k+1)) :=
    (hg.mono (ht k hk)).intervalIntegrable
  have hprod (k : ℕ) (hk : k < n) : IntervalIntegrable (fun s => f s * g s) volume (t k) (t (k+1)) :=
    ((hf.mul hg).mono (ht k hk)).intervalIntegrable
  have habs (k : ℕ) (hk : k < n) : IntervalIntegrable (fun s => |g s|) volume (t k) (t (k+1)) :=
    (hg.abs.mono (ht k hk)).intervalIntegrable
  change dist (∑ k ∈ Finset.range n, f (t (k+1)) * ∫ s in t k..t (k+1), g s) _ < ε
  rw [Real.dist_eq, ← hzero, ← hlast, ← sum_integral_adjacent_intervals hprod, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ k ∈ Finset.range n, |f (t (k+1)) * (∫ s in t k..t (k+1), g s) -
        ∫ s in t k..t (k+1), f s * g s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, e * ∫ s in t k..t (k+1), |g s| := by
      apply Finset.sum_le_sum
      intro k hk
      have hkn := Finset.mem_range.mp hk
      have ho := mono n (Nat.le_succ k)
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((hgp k hkn).const_mul _) (hprod k hkn),
        ← intervalIntegral.integral_const_mul]
      simp_rw [← sub_mul, ← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le ho
      · apply Eventually.of_forall
        intro s hs
        rw [norm_mul, Real.norm_eq_abs]
        have h1 := ht k hkn (right_mem_uIcc : t (k+1) ∈ uIcc (t k) (t (k+1)))
        have h2 := ht k hkn (uIoc_subset_uIcc (by rw [uIoc_of_le ho]; exact hs))
        have h3 : dist (t (k+1)) s < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.2)]
          exact (sub_le_sub_left hs.1.le _).trans_lt (nmesh k hkn)
        exact mul_le_mul_of_nonneg_right (by simpa only [Real.dist_eq] using (hU _ h1 _ h2 h3).le)
          (norm_nonneg _)
      · exact (habs k hkn).const_mul e
    _ = e*A := by rw [← Finset.mul_sum, sum_integral_adjacent_intervals habs, hzero, hlast]
    _ < ε := by dsimp [e]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith

end PHYS20911.Section32

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace PHYS20911.BrownianIto

/-- The compensated multiplicative update over a time cell with variance v. -/
noncomputable def factor (v : ℝ≥0) (σ x : ℝ) : ℝ :=
  Real.exp (σ*x - σ^2*(v : ℝ)/2)

/-- The error relative to the predictable, left-endpoint linear update. -/
noncomputable def defect (v : ℝ≥0) (σ x : ℝ) : ℝ := factor v σ x - 1 - σ*x

theorem integral_factor_pow (v : ℝ≥0) (σ : ℝ) (n : ℕ) :
    ∫ x, (factor v σ x)^n ∂gaussianReal 0 v =
      Real.exp (((n : ℝ)^2 - n)*σ^2*(v : ℝ)/2) := by
  have he (x : ℝ) : (factor v σ x)^n =
      Real.exp (-(n : ℝ)*σ^2*(v : ℝ)/2) * Real.exp (((n : ℝ)*σ)*x) := by
    rw [factor, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul, ← mgf, mgf_fun_id_gaussianReal, ← Real.exp_add]
  congr 1
  ring

theorem integral_factor (v : ℝ≥0) (σ : ℝ) : ∫ x, factor v σ x ∂gaussianReal 0 v = 1 := by
  simpa using integral_factor_pow v σ 1

theorem integral_factor_sq (v : ℝ≥0) (σ : ℝ) :
    ∫ x, (factor v σ x)^2 ∂gaussianReal 0 v = Real.exp (σ^2*(v : ℝ)) := by
  convert integral_factor_pow v σ 2 using 2
  push_cast
  ring

theorem factor_memLp_two (v : ℝ≥0) (σ : ℝ) : MemLp (factor v σ) 2 (gaussianReal 0 v) := by
  apply (memLp_two_iff_integrable_sq (by unfold factor; fun_prop)).mpr
  apply Integrable.of_integral_ne_zero
  rw [integral_factor_sq]
  exact Real.exp_ne_zero _

theorem integral_x_mul_factor (v : ℝ≥0) (σ : ℝ) :
    ∫ x, x * factor v σ x ∂gaussianReal 0 v = (v : ℝ)*σ := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (0*t + (v : ℝ)*t^2/2))
      (Real.exp ((v : ℝ)*σ^2/2) * ((v : ℝ)*σ)) σ := by
    convert (((hasDerivAt_const σ (v : ℝ)).mul ((hasDerivAt_id σ).pow 2)).div_const 2).exp using 1 <;>
      simp
    ring
  have hm := deriv_mgf (X := (fun x : ℝ ↦ x)) (μ := gaussianReal 0 v) (t := σ) (by simp)
  rw [mgf_fun_id_gaussianReal, hd.deriv] at hm
  have hf (x : ℝ) : x * factor v σ x =
      Real.exp (-(σ^2*(v : ℝ)/2)) * (x * Real.exp (σ*x)) := by
    rw [factor, Real.exp_sub, Real.exp_neg]
    ring
  simp_rw [hf]
  rw [integral_const_mul, ← hm, ← mul_assoc, ← Real.exp_add]
  simp [show -(σ^2*(v : ℝ)/2) + (v : ℝ)*σ^2/2 = 0 by ring]

private theorem centered_sq (v : ℝ≥0) : ∫ x, x^2 ∂gaussianReal 0 v = (v : ℝ) := by
  have h : variance id (gaussianReal 0 v) = (v : ℝ) := variance_id_gaussianReal
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h
  exact h

theorem integral_defect (v : ℝ≥0) (σ : ℝ) : ∫ x, defect v σ x ∂gaussianReal 0 v = 0 := by
  have hF := (factor_memLp_two v σ).integrable (by norm_num)
  have hX : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) := (memLp_id_gaussianReal 2).integrable (by norm_num)
  simp only [defect]
  erw [integral_sub (hF.sub (integrable_const 1)) (hX.const_mul σ),
    integral_sub hF (integrable_const 1), integral_factor, integral_const, integral_const_mul,
    integral_id_gaussianReal]
  simp

private theorem expanded (f x σ : ℝ) :
    (f-1-σ*x)^2 = (((f^2 + 1) + σ^2*x^2) - 2*f) + 2*σ*x - (2*σ)*(x*f) := by ring

theorem integral_defect_sq (v : ℝ≥0) (σ : ℝ) :
    ∫ x, (defect v σ x)^2 ∂gaussianReal 0 v = Real.exp (σ^2*(v : ℝ)) - 1 - σ^2*(v : ℝ) := by
  have hF := factor_memLp_two v σ
  have hX : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have hF2 := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  have hX2 := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mp hX
  have hf := hF.integrable (by norm_num)
  have hx := hX.integrable (by norm_num)
  have hc := integrable_const (μ := gaussianReal 0 v) (1 : ℝ)
  have hA := (hF2.add hc).add (hX2.const_mul (σ^2))
  have hB := hA.sub (hf.const_mul 2)
  have hC := hB.add (hx.const_mul (2*σ))
  simp only [defect, expanded]
  erw [integral_sub hC ((hX.integrable_mul hF).const_mul _),
    integral_add hB (hx.const_mul _), integral_sub hA (hf.const_mul _),
    integral_add (hF2.add hc) (hX2.const_mul _), integral_add hF2 hc]
  simp only [Pi.mul_apply, integral_const_mul, integral_factor_sq, integral_const, probReal_univ, one_smul,
    centered_sq, integral_factor, integral_x_mul_factor]
  have hh : ∫ x, (2*σ)*x ∂gaussianReal 0 v = 0 := by
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  erw [hh]
  ring

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- An elementary isometry for a sum of square-integrable predictable
weights times centered innovations with deterministic second moment. -/
theorem weighted_centered_isometry [IsProbabilityMeasure P]
    (F : Filtration ℕ mΩ) (W D : ℕ → Ω → ℝ)
    (hW : ∀ k, Measurable[F k] (W k)) (hD : ∀ k, Measurable[F (k+1)] (D k))
    (hW₂ : ∀ k, MemLp (W k) 2 P) (hD₂ : ∀ k, MemLp (D k) 2 P)
    (hi : ∀ k (f : Ω → ℝ), Measurable[F k] f → IndepFun f (D k) P)
    (hzero : ∀ k, ∫ ω, D k ω ∂P = 0) (n : ℕ) :
    (∫ ω, (∑ k ∈ Finset.range n, W k ω * D k ω)^2 ∂P) =
      ∑ k ∈ Finset.range n, (∫ ω, (W k ω)^2 ∂P) * (∫ ω, (D k ω)^2 ∂P) := by
  let R (k : ℕ) (ω : Ω) := W k ω * D k ω
  have hr (k : ℕ) : Measurable[F (k+1)] (R k) :=
    ((hW k).mono (F.mono (Nat.le_succ k)) le_rfl).mul (hD k)
  have hi2 (k : ℕ) : IndepFun (fun ω ↦ (W k ω)^2) (fun ω ↦ (D k ω)^2) P :=
    (hi k _ (hW k)).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hw2 (k : ℕ) := (memLp_two_iff_integrable_sq (hW₂ k).aestronglyMeasurable).mp (hW₂ k)
  have hd2 (k : ℕ) := (memLp_two_iff_integrable_sq (hD₂ k).aestronglyMeasurable).mp (hD₂ k)
  have hL (k : ℕ) : MemLp (R k) 2 P := by
    refine (memLp_two_iff_integrable_sq ((hr k).mono (F.le _) le_rfl).aestronglyMeasurable).mpr ?_
    have ht := (hi2 k).integrable_mul (hw2 k) (hd2 k)
    simpa only [R, mul_pow, Pi.mul_def] using ht
  have hint (k l : ℕ) : Integrable (fun ω ↦ R k ω * R l ω) P :=
    (hL k).integrable_mul (hL l)
  have orth (k l : ℕ) (hkl : k < l) : (∫ ω, R k ω * R l ω ∂P) = 0 := by
    let A (ω : Ω) := R k ω * W l ω
    have hA : Measurable[F l] A := ((hr k).mono (F.mono (Nat.succ_le_of_lt hkl)) le_rfl).mul (hW l)
    have hsep := (hi l _ hA).integral_fun_mul_eq_mul_integral
      (hA.mono (F.le _) le_rfl).aestronglyMeasurable (hD₂ l).aestronglyMeasurable
    rw [hzero, mul_zero] at hsep
    simpa only [A, R, mul_assoc] using hsep
  have hcross (k l : ℕ) (hne : l ≠ k) : (∫ ω, R k ω * R l ω ∂P) = 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa only [mul_comm] using orth l k h
    · exact orth k l h
  have hdiag (k : ℕ) : ∫ ω, R k ω * R k ω ∂P =
      (∫ ω, (W k ω)^2 ∂P) * (∫ ω, (D k ω)^2 ∂P) := by
    have hh := (hi2 k).integral_fun_mul_eq_mul_integral
      (hw2 k).aestronglyMeasurable (hd2 k).aestronglyMeasurable
    simpa only [R, ← pow_two, mul_pow] using hh
  calc (∫ ω, (∑ k ∈ Finset.range n, R k ω)^2 ∂P)
      = ∫ ω, ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, R k ω * R l ω ∂P := by
        simp_rw [sq, Finset.sum_mul_sum]
    _ = ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, ∫ ω, R k ω * R l ω ∂P := by
        rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint k l]
        exact Finset.sum_congr rfl fun k _ ↦ integral_finsetSum _ fun l _ ↦ hint k l
    _ = _ := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.sum_eq_single k (fun l _ hlk ↦ hcross k l hlk) (fun h ↦ absurd hk h)]
        exact hdiag k


/-- On any deterministic nondecreasing grid, the exponential remainder has
an exact predictable weighted isometry. The filtration may include independent initial data.
The weights need only be square integrable. -/
theorem brownian_weighted_defect_isometry_filtered
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (F : Filtration ℝ≥0 mΩ)
    (hm : ∀ s, Measurable[F s] (B s))
    (hind : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap (fun ω (u : ℝ≥0) ↦ B (s+u) ω - B s ω) inferInstance)
      (F s) P)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (σ : ℝ) (W : ℕ → Ω → ℝ)
    (hw : ∀ k, Measurable[F (t k)] (W k))
    (hw₂ : ∀ k, MemLp (W k) 2 P) (n : ℕ) :
    MemLp (fun ω ↦ ∑ k ∈ Finset.range n, W k ω *
      defect (t (k+1) - t k) σ (B (t (k+1)) ω - B (t k) ω)) 2 P ∧
    (∫ ω, (∑ k ∈ Finset.range n, W k ω *
      defect (t (k+1) - t k) σ (B (t (k+1)) ω - B (t k) ω))^2 ∂P) =
      ∑ k ∈ Finset.range n, (∫ ω, (W k ω)^2 ∂P) *
        (Real.exp (σ^2 * ((t (k+1) - t k : ℝ≥0) : ℝ)) - 1 -
         σ^2 * ((t (k+1) - t k : ℝ≥0) : ℝ)) := by
  let : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let Fₙ : Filtration ℕ mΩ := ⟨fun k ↦ F (t k), F.mono'.comp ht, fun k ↦ F.le (t k)⟩
  let δ (k : ℕ) := t (k+1) - t k
  let inc (k : ℕ) (ω : Ω) := B (t (k+1)) ω - B (t k) ω
  let D (k : ℕ) (ω : Ω) := defect (δ k) σ (inc k ω)
  have heq (k : ℕ) : t k + δ k = t (k+1) := add_tsub_cancel_of_le (ht (Nat.le_succ k))
  have law (k : ℕ) : HasLaw (inc k) (gaussianReal 0 (δ k)) P := by
    simpa only [inc, heq k] using (hB.shift (t k)).hasLaw_eval (δ k)
  have hdm (k : ℕ) : Measurable (defect (δ k) σ) := by unfold defect factor; fun_prop
  have hd (k : ℕ) : Measurable[Fₙ (k+1)] (D k) :=
    (hdm k).comp ((hm (t (k+1))).sub
      ((hm (t k)).mono (F.mono (ht (Nat.le_succ k))) le_rfl))
  have hdL (k : ℕ) : MemLp (D k) 2 P := by
    have hc : MemLp (defect (δ k) σ) 2 (gaussianReal 0 (δ k)) :=
      ((factor_memLp_two (δ k) σ).sub (memLp_const (1 : ℝ))).sub ((memLp_id_gaussianReal 2).const_mul σ)
    exact (law k).memLp_comp hc
  have hi (k : ℕ) (f : Ω → ℝ) (hf : Measurable[Fₙ k] f) : IndepFun f (D k) P := by
    have full : IndepFun f (fun ω (u : ℝ≥0) ↦ B (t k + u) ω - B (t k) ω) P :=
      (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_left (hind (t k)).symm hf.comap_le)
    have hres : Measurable (fun (w : ℝ≥0 → ℝ) ↦ defect (δ k) σ (w (δ k))) :=
      (hdm k).comp (measurable_pi_apply _)
    simpa only [Function.comp_def, id_eq, D, inc, heq k] using full.comp measurable_id hres
  have hz (k : ℕ) : (∫ ω, D k ω ∂P) = 0 :=
    ((law k).integral_comp (hdm k).aestronglyMeasurable).trans (integral_defect (δ k) σ)
  have hsq (k : ℕ) : (∫ ω, (D k ω)^2 ∂P) =
      Real.exp (σ^2 * (δ k : ℝ)) - 1 - σ^2 * (δ k : ℝ) :=
    ((law k).integral_comp ((hdm k).pow_const 2).aestronglyMeasurable).trans (integral_defect_sq (δ k) σ)
  constructor
  · apply memLp_finsetSum
    intro k _
    have hWm := (hw₂ k).aestronglyMeasurable
    have hDm := (hdL k).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq (hWm.mul hDm)).mpr
    have hsep : IndepFun (fun ω ↦ (W k ω)^2) (fun ω ↦ (D k ω)^2) P :=
      (hi k _ (hw k)).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have hInt := hsep.integrable_mul ((memLp_two_iff_integrable_sq hWm).mp (hw₂ k))
      ((memLp_two_iff_integrable_sq hDm).mp (hdL k))
    simpa only [D, inc, δ, mul_pow, Pi.mul_def] using hInt
  · refine (weighted_centered_isometry Fₙ W D hw hd hw₂ hdL hi hz n).trans ?_
    exact Finset.sum_congr rfl fun k _ ↦ congrArg (_ * ·) (hsq k)


/-- On any deterministic nondecreasing grid, the exponential remainder has
an exact predictable weighted isometry. The past is the Brownian natural
filtration and the weights need only be square integrable. -/
theorem brownian_weighted_defect_isometry
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (t : ℕ → ℝ≥0) (ht : Monotone t) (σ : ℝ) (W : ℕ → Ω → ℝ)
    (hw : ∀ k, Measurable[Filtration.natural B (fun s ↦ (hm s).stronglyMeasurable) (t k)] (W k))
    (hw₂ : ∀ k, MemLp (W k) 2 P) (n : ℕ) :
    (∫ ω, (∑ k ∈ Finset.range n, W k ω *
      defect (t (k+1) - t k) σ (B (t (k+1)) ω - B (t k) ω))^2 ∂P) =
      ∑ k ∈ Finset.range n, (∫ ω, (W k ω)^2 ∂P) *
        (Real.exp (σ^2 * ((t (k+1) - t k : ℝ≥0) : ℝ)) - 1 -
         σ^2 * ((t (k+1) - t k : ℝ≥0) : ℝ)) := by
  let F := Filtration.natural B (fun s ↦ (hm s).stronglyMeasurable)
  have ha := Filtration.stronglyAdapted_natural (fun s ↦ (hm s).stronglyMeasurable)
  refine (brownian_weighted_defect_isometry_filtered hB F (fun s ↦ (ha s).measurable) ?_ t ht σ W hw hw₂ n).2
  intro s
  rw [show F s = _ from Filtration.natural_eq_comap B (fun s ↦ (hm s).stronglyMeasurable) s]
  exact (IndepFun_iff_Indep _ _ _).mp (hB.indepFun_shift s)

omit mΩ in
/-- The state increment decomposes into the left-point Itô summand and
the local exponential remainder, pointwise along every monotone grid. -/
theorem sum_defect_eq_left_error {B : ℝ≥0 → Ω → ℝ} (t : ℕ → ℝ≥0) (ht : Monotone t)
    (σ : ℝ) (n : ℕ) (ω : Ω) :
    (∑ k ∈ Finset.range n, factor (t k) σ (B (t k) ω) *
      defect (t (k+1)-t k) σ (B (t (k+1)) ω - B (t k) ω)) =
    factor (t n) σ (B (t n) ω) - factor (t 0) σ (B (t 0) ω) -
      ∑ k ∈ Finset.range n, σ * factor (t k) σ (B (t k) ω) * (B (t (k+1)) ω - B (t k) ω) := by
  let G (k : ℕ) := factor (t k) σ (B (t k) ω)
  have he (k : ℕ) : G k * factor (t (k+1)-t k) σ (B (t (k+1)) ω - B (t k) ω) = G (k+1) := by
    unfold G factor
    rw [← Real.exp_add, NNReal.coe_sub (ht (Nat.le_succ k))]
    congr 1
    ring
  calc _ = ∑ k ∈ Finset.range n, ((G (k+1) - G k) -
        σ * G k * (B (t (k+1)) ω - B (t k) ω)) := by
        apply Finset.sum_congr rfl
        intro k _
        change G k * (_ - 1 - _) = _
        rw [mul_sub, mul_sub, he]
        ring
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_range_sub]

/-- Exact mean-square error of the left Riemann sums for the Brownian
stochastic exponential. Only Brownian finite-dimensional laws and the natural
filtration are used. -/
theorem mean_square_left_error {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (t : ℕ → ℝ≥0) (ht : Monotone t) (σ : ℝ) (n : ℕ) :
    (∫ ω, (factor (t n) σ (B (t n) ω) - factor (t 0) σ (B (t 0) ω) -
      ∑ k ∈ Finset.range n, σ * factor (t k) σ (B (t k) ω) * (B (t (k+1)) ω - B (t k) ω))^2 ∂P) =
    ∑ k ∈ Finset.range n, Real.exp (σ^2 * (t k : ℝ)) *
      (Real.exp (σ^2 * ((t (k+1) - t k : ℝ≥0) : ℝ)) - 1 - σ^2 * ((t (k+1)-t k : ℝ≥0) : ℝ)) := by
  let W (k : ℕ) (ω : Ω) := factor (t k) σ (B (t k) ω)
  have hfact (k : ℕ) : Measurable (factor (t k) σ) := by unfold factor; fun_prop
  have ha := Filtration.stronglyAdapted_natural (fun s ↦ (hm s).stronglyMeasurable)
  have hw (k : ℕ) :
      Measurable[Filtration.natural B (fun s ↦ (hm s).stronglyMeasurable) (t k)] (W k) :=
    (hfact k).comp (ha (t k)).measurable
  have hw₂ (k : ℕ) : MemLp (W k) 2 P := (hB.hasLaw_eval (t k)).memLp_comp (factor_memLp_two _ _)
  have hs (k : ℕ) : (∫ ω, (W k ω)^2 ∂P) = Real.exp (σ^2*(t k : ℝ)) :=
    ((hB.hasLaw_eval (t k)).integral_comp ((hfact k).pow_const 2).aestronglyMeasurable).trans
      (integral_factor_sq _ _)
  simp_rw [← sum_defect_eq_left_error t ht σ n]
  exact (brownian_weighted_defect_isometry hB hm t ht σ W hw hw₂ n).trans
    (Finset.sum_congr rfl fun k _ ↦ congrArg (· * _) (hs k))

/-- Left-point equidistant grid on [0,T]. -/
noncomputable def clock (T : ℝ≥0) (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) * (T / (n : ℝ≥0))

theorem clock_mono (T : ℝ≥0) (n : ℕ) : Monotone (clock T n) :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) zero_le

theorem clock_last (T : ℝ≥0) {n : ℕ} (hn : 0 < n) : clock T n n = T := by
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')

theorem clock_diff (T : ℝ≥0) (n k : ℕ) :
    clock T n (k+1) - clock T n k = T / (n : ℝ≥0) := by
  simp [clock, add_mul]

/-- At each fixed deterministic horizon the compensated Brownian exponential
is the mean-square limit of its left-point Itô sums. -/
theorem brownian_exponential_ito_left_L2
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (σ : ℝ) (T : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (factor T σ (B T ω) - factor 0 σ (B 0 ω) -
      ∑ k ∈ Finset.range n, σ * factor (clock T n k) σ (B (clock T n k) ω) *
        (B (clock T n (k+1)) ω - B (clock T n k) ω))^2 ∂P) atTop (𝓝 0) := by
  let Q := σ^2*(T : ℝ)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hsmall : ∀ᶠ n : ℕ in atTop, Q/(n : ℝ) < 1 :=
    (tendsto_const_div_atTop_nhds_zero_nat Q).eventually (gt_mem_nhds zero_lt_one)
  refine squeeze_zero' (g := fun n : ℕ ↦ Real.exp Q * Q^2 / (n : ℝ))
    (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat _)
  filter_upwards [eventually_gt_atTop 0, hsmall] with n hn hsmalln
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : 0 ≤ Q/(n : ℝ) := div_nonneg hQ hnR.le
  have herr := Real.norm_exp_sub_one_sub_id_le (x := Q/(n : ℝ))
    (by simpa only [Real.norm_eq_abs, abs_of_nonneg hu] using hsmalln.le)
  have hlocal : Real.exp (Q/(n : ℝ)) - 1 - Q/(n : ℝ) ≤ (Q/(n : ℝ))^2 := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, abs_of_nonneg hu] using herr)
  have hs := mean_square_left_error hB hm (clock T n) (clock_mono T n) σ n
  rw [clock_last T hn, show clock T n 0 = 0 by simp [clock]] at hs
  rw [hs]
  calc _ ≤ ∑ _k ∈ Finset.range n, Real.exp Q * (Q/(n : ℝ))^2 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [clock_diff, NNReal.coe_div, NNReal.coe_natCast]
          rw [show σ^2*((T : ℝ)/(n : ℝ)) = Q/(n : ℝ) by dsimp [Q]; ring]
          have hkT : clock T n k ≤ T := (clock_mono T n (Finset.mem_range.mp hk).le).trans_eq (clock_last T hn)
          have hExp : Real.exp (σ^2*(clock T n k : ℝ)) ≤ Real.exp Q :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hkT) (sq_nonneg σ))
          exact (mul_le_mul_of_nonneg_left hlocal (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_right hExp (sq_nonneg _))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp


/-- The Brownian exponential error with past-dependent left weights vanishes
in mean square. This statement also applies to an enlarged filtration
that includes a random initial history independent of the future noise. -/
theorem weighted_defect_tendsto_zero
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (F : Filtration ℝ≥0 mΩ)
    (hm : ∀ s, Measurable[F s] (B s))
    (hind : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap (fun ω (u : ℝ≥0) ↦ B (s+u) ω - B s ω) inferInstance)
      (F s) P)
    (W : ℝ≥0 → Ω → ℝ) (hw : ∀ t, Measurable[F t] (W t))
    (hw₂ : ∀ t, MemLp (W t) 2 P) (T : ℝ≥0) (σ C : ℝ)
    (hbound : ∀ t ≤ T, (∫ ω, W t ω ^ 2 ∂P) ≤ C) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (∑ k ∈ Finset.range n, W (clock T n k) ω *
      defect (T/n) σ (B (clock T n (k+1)) ω - B (clock T n k) ω))^2 ∂P) atTop (𝓝 0) := by
  let Q := σ^2*(T : ℝ)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hsmall : ∀ᶠ n : ℕ in atTop, Q/(n : ℝ) < 1 :=
    (tendsto_const_div_atTop_nhds_zero_nat Q).eventually (gt_mem_nhds zero_lt_one)
  refine squeeze_zero' (g := fun n : ℕ ↦ C * Q^2 / (n : ℝ))
    (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat _)
  filter_upwards [eventually_gt_atTop 0, hsmall] with n hn hsmalln
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : 0 ≤ Q/(n : ℝ) := div_nonneg hQ hnR.le
  have herr := Real.norm_exp_sub_one_sub_id_le (x := Q/(n : ℝ))
    (by simpa only [Real.norm_eq_abs, abs_of_nonneg hu] using hsmalln.le)
  have hlocal : Real.exp (Q/(n : ℝ)) - 1 - Q/(n : ℝ) ≤ (Q/(n : ℝ))^2 := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, abs_of_nonneg hu] using herr)
  have hs := (brownian_weighted_defect_isometry_filtered hB F hm hind (clock T n) (clock_mono T n) σ
    (fun k ↦ W (clock T n k)) (fun k ↦ hw _) (fun k ↦ hw₂ _) n).2
  simp only [clock_diff, NNReal.coe_div, NNReal.coe_natCast] at hs
  rw [hs]
  calc _ ≤ ∑ _k ∈ Finset.range n, C * (Q/(n : ℝ))^2 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [show σ^2*((T : ℝ)/(n : ℝ)) = Q/(n : ℝ) by dsimp [Q]; ring]
          have hkT : clock T n k ≤ T := (clock_mono T n (Finset.mem_range.mp hk).le).trans_eq (clock_last T hn)
          exact (mul_le_mul_of_nonneg_left hlocal (integral_nonneg fun _ ↦ sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_right (hbound _ hkT) (sq_nonneg _))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp


/-- The probability of a fixed error tends to zero as soon as its mean
square does. Integrability of the squares is explicit. -/
theorem tendstoInMeasure_zero_of_meanSquare [IsFiniteMeasure P] {R : ℕ → Ω → ℝ}
    (hi : ∀ n, MemLp (R n) 2 P)
    (ht : Tendsto (fun n ↦ ∫ ω, R n ω ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P R atTop (fun _ ↦ 0) := by
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ ?_) (g := fun n ↦ (∫ ω, R n ω ^ 2 ∂P) / ε^2) ?_
  · have hs : {ω | ε ≤ ‖R n ω - 0‖} = {ω | ε^2 ≤ R n ω ^ 2} := by
      ext ω
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs]
      calc ε ≤ |R n ω| ↔ ε^2 ≤ |R n ω|^2 := by
             exact (pow_le_pow_iff_left₀ hε.le (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)).symm
        _ ↔ _ := by rw [sq_abs]
    rw [hs, le_div_iff₀ (sq_pos_of_pos hε), mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((memLp_two_iff_integrable_sq (hi n).aestronglyMeasurable).mp (hi n)) (ε^2)
  · simpa only [zero_div] using ht.div_const (ε^2)

/-- The vanishing weighted remainder in the measure-theoretic definition of
convergence in probability. -/
theorem weighted_defect_tendstoInMeasure
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (F : Filtration ℝ≥0 mΩ)
    (hm : ∀ s, Measurable[F s] (B s))
    (hind : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap (fun ω (u : ℝ≥0) ↦ B (s+u) ω - B s ω) inferInstance)
      (F s) P)
    (W : ℝ≥0 → Ω → ℝ) (hw : ∀ t, Measurable[F t] (W t))
    (hw₂ : ∀ t, MemLp (W t) 2 P) (T : ℝ≥0) (σ C : ℝ)
    (hbound : ∀ t ≤ T, (∫ ω, W t ω ^ 2 ∂P) ≤ C) :
    TendstoInMeasure P (fun n ω ↦ ∑ k ∈ Finset.range n, W (clock T n k) ω *
      defect (T/n) σ (B (clock T n (k+1)) ω - B (clock T n k) ω)) atTop (fun _ ↦ 0) := by
  let : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  apply tendstoInMeasure_zero_of_meanSquare _ (weighted_defect_tendsto_zero hB F hm hind W hw hw₂ T σ C hbound)
  intro n
  have hh := (brownian_weighted_defect_isometry_filtered hB F hm hind (clock T n) (clock_mono T n) σ
    (fun k ↦ W (clock T n k)) (fun k ↦ hw _) (fun k ↦ hw₂ _) n).1
  simpa only [clock_diff] using hh


/-- Random primitive of an ordinary time-integrable forcing. -/
noncomputable def primitive (v₀ : Ω → ℝ) (g : ℝ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  v₀ ω + ∫ s in (0 : ℝ)..(t : ℝ), g s ω

noncomputable def productProcess (B : ℝ≥0 → Ω → ℝ) (σ : ℝ) (v₀ : Ω → ℝ)
    (g : ℝ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  factor t σ (B t ω) * primitive v₀ g t ω

omit mΩ in
private theorem sum_product_identity (B V : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (σ : ℝ) (n : ℕ) (ω : Ω)
    : let M := fun u ↦ factor u σ (B u ω)
      let X := fun u ↦ M u * V u ω
    X (t n) - X (t 0) -
      (∑ k ∈ Finset.range n, σ * X (t k) * (B (t (k+1)) ω - B (t k) ω)) -
      (∑ k ∈ Finset.range n, M (t (k+1)) * (V (t (k+1)) ω - V (t k) ω)) =
      ∑ k ∈ Finset.range n, X (t k) * defect (t (k+1)-t k) σ (B (t (k+1)) ω - B (t k) ω) := by
  intro M X
  have he (k : ℕ) : M (t k) * factor (t (k+1)-t k) σ (B (t (k+1)) ω - B (t k) ω) = M (t (k+1)) := by
    dsimp [M, factor]
    rw [← Real.exp_add, NNReal.coe_sub (ht (Nat.le_succ k))]
    congr 1
    ring
  rw [← Finset.sum_range_sub (fun k ↦ X (t k)), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [X, defect]
  linear_combination -(V (t k) ω) * he k

private theorem left_limit_of_errors [IsFiniteMeasure P]
    (S R A : ℕ → Ω → ℝ) (d J : Ω → ℝ)
    (hid : ∀ᶠ n in atTop, ∀ ω, d ω - S n ω - A n ω = R n ω)
    (hr : TendstoInMeasure P R atTop (fun _ ↦ 0)) (ha : TendstoInMeasure P A atTop J) :
    TendstoInMeasure P S atTop (fun ω ↦ d ω - J ω) := by
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro ε hε
  have hε' : 0 < ε/2 := by linarith
  have hr' := tendstoInMeasure_iff_measureReal_norm.mp hr (ε/2) hε'
  have ha' := tendstoInMeasure_iff_measureReal_norm.mp ha (ε/2) hε'
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg)
    (g := fun n ↦ P.real {ω | ε/2 ≤ ‖R n ω - 0‖} + P.real {ω | ε/2 ≤ ‖A n ω - J ω‖})
    ?_ (by simpa only [add_zero] using hr'.add ha')
  filter_upwards [hid] with n hn
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  by_contra hfail
  have h1 : |R n ω| < ε/2 := lt_of_not_ge (fun h ↦ hfail (Or.inl (by simpa using h)))
  have h2 : |A n ω - J ω| < ε/2 := lt_of_not_ge (fun h ↦ hfail (Or.inr (by simpa using h)))
  have hbad : ε ≤ |S n ω - (d ω - J ω)| := hω
  have hid' : S n ω - (d ω - J ω) = -(R n ω + (A n ω - J ω)) := by linarith [hn ω]
  rw [hid', abs_neg] at hbad
  linarith [abs_add_le (R n ω) (A n ω - J ω)]

omit mΩ in
private theorem primitive_diff (v₀ : Ω → ℝ) (g : ℝ → Ω → ℝ) (ω : Ω)
    {T u v : ℝ≥0} (hg : ContinuousOn (fun s : ℝ ↦ g s ω) (Icc 0 (T : ℝ)))
    (huv : u ≤ v) (hv : v ≤ T) :
    primitive v₀ g v ω - primitive v₀ g u ω = ∫ s in (u : ℝ)..(v : ℝ), g s ω := by
  have hi {l r : ℝ≥0} (hlr : l ≤ r) (hr : r ≤ T) :
      IntervalIntegrable (fun s : ℝ ↦ g s ω) volume (l : ℝ) (r : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by exact_mod_cast hlr)]
    exact hg.mono (Icc_subset_Icc l.coe_nonneg (by exact_mod_cast hr))
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hi (l := 0) zero_le (huv.trans hv)) (hi huv hv)
  simp only [NNReal.coe_zero] at h
  unfold primitive
  linarith

/-- At each finite T, left-point sums for the product of a Brownian
stochastic exponential and a random time primitive converge in probability
to the process increment less its ordinary drift integral. -/
theorem product_ito_sums
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (F : Filtration ℝ≥0 mΩ)
    (hm : ∀ s, Measurable[F s] (B s))
    (hind : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap (fun ω (u : ℝ≥0) ↦ B (s+u) ω - B s ω) inferInstance)
      (F s) P)
    (σ : ℝ) (v₀ : Ω → ℝ) (g : ℝ → Ω → ℝ) (T : ℝ≥0)
    (hg : ∀ᵐ ω ∂P, ContinuousOn (fun s : ℝ ↦ g s ω) (Icc 0 (T : ℝ)))
    (hw : ∀ t, Measurable[F t] (productProcess B σ v₀ g t))
    (hw₂ : ∀ t, MemLp (productProcess B σ v₀ g t) 2 P)
    (C : ℝ) (hbound : ∀ t ≤ T, (∫ ω, (productProcess B σ v₀ g t ω)^2 ∂P) ≤ C) :
    TendstoInMeasure P (fun n ω ↦ ∑ k ∈ Finset.range n,
      σ * productProcess B σ v₀ g (clock T n k) ω * (B (clock T n (k+1)) ω - B (clock T n k) ω))
      atTop (fun ω ↦ productProcess B σ v₀ g T ω - productProcess B σ v₀ g 0 ω -
        ∫ u in (0 : ℝ)..(T : ℝ), factor u.toNNReal σ (B u.toNNReal ω) * g u ω) := by
  let : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let V := primitive v₀ g
  let X := productProcess B σ v₀ g
  let M (t : ℝ≥0) (ω : Ω) := factor t σ (B t ω)
  let A (n : ℕ) (ω : Ω) := ∑ k ∈ Finset.range n,
    M (clock T n (k+1)) ω * (V (clock T n (k+1)) ω - V (clock T n k) ω)
  let J (ω : Ω) := ∫ u in (0 : ℝ)..(T : ℝ), M u.toNNReal ω * g u ω
  have hr := weighted_defect_tendstoInMeasure hB.toIsPreBrownianReal F hm hind X hw hw₂ T σ C hbound
  apply left_limit_of_errors _ _ A _ J _ hr
  · have hm' (u : ℝ≥0) : Measurable (M u) := by
      exact (show Measurable (factor u σ) by unfold factor; fun_prop).comp ((hm u).mono (F.le _) le_rfl)
    have hV (u : ℝ≥0) : Measurable (V u) := by
      have hh := ((hw u).mono (F.le _) le_rfl).div (hm' u)
      convert hh using 1
      ext ω
      dsimp [V, M, productProcess]
      field_simp [factor, Real.exp_ne_zero]
    apply tendstoInMeasure_of_tendsto_ae (fun n ↦
      (Finset.measurable_fun_sum _ (fun k _ ↦ (hm' _).mul ((hV _).sub (hV _)))).aestronglyMeasurable)
    filter_upwards [hg, hB.cont] with ω hcont hBcont
    let f (z : ℝ) := M z.toNNReal ω
    have hc : Continuous f := by dsimp [f, M, factor]; fun_prop
    have hq := PHYS20911.Section32.right_quadrature_tendsto T.coe_nonneg hc.continuousOn hcont
      (fun n k ↦ (clock T n k : ℝ)) (fun n ↦ by simp [clock])
      (fun n hn ↦ by rw [clock_last T hn]) (fun n _ _ h ↦ by exact_mod_cast clock_mono T n h)
      (by
        intro η hη
        filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).eventually (gt_mem_nhds hη)]
          with n hn k hk
        have h := congrArg NNReal.toReal (clock_diff T n k)
        simpa only [NNReal.coe_sub (clock_mono T n (Nat.le_succ k)), NNReal.coe_div, NNReal.coe_natCast]
          using h.trans_lt hn)
    apply hq.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkv : clock T n (k+1) ≤ T :=
      (clock_mono T n (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans_eq (clock_last T hn)
    simp only [f, Real.toNNReal_coe, Pi.mul_apply, Pi.sub_apply, V]
    rw [primitive_diff v₀ g ω hcont (clock_mono T n (Nat.le_succ k)) hkv]
  · filter_upwards [eventually_gt_atTop 0] with n hn ω
    have hh := sum_product_identity B V (clock T n) (clock_mono T n) σ n ω
    simpa only [clock_last T hn, show clock T n 0 = 0 by simp [clock], clock_diff, A, M, V, X, productProcess] using hh


/-- The state evaluated at a delayed time, using its initial history before zero. -/
noncomputable def pastValue (φ : ℝ → Ω → ℝ) (X : ℝ≥0 → Ω → ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  if 0 ≤ s then X s.toNNReal ω else φ s ω

/-- Left-point Itô interpretation of the delayed equation whenever its random
ordinary primitive is the integrating-factor primitive of that equation. -/
theorem delayed_product_ito_sums
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (F : Filtration ℝ≥0 mΩ)
    (hm : ∀ s, Measurable[F s] (B s))
    (hind : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap (fun ω (u : ℝ≥0) ↦ B (s+u) ω - B s ω) inferInstance)
      (F s) P)
    (a b σ : ℝ) (h T : ℝ≥0) (v₀ : Ω → ℝ) (g φ : ℝ → Ω → ℝ)
    (hg : ∀ᵐ ω ∂P, ContinuousOn (fun s : ℝ ↦ g s ω) (Icc 0 (T : ℝ)))
    (hw : ∀ t, Measurable[F t] (productProcess B σ v₀ g t))
    (hw₂ : ∀ t, MemLp (productProcess B σ v₀ g t) 2 P)
    (C : ℝ) (hbound : ∀ t ≤ T, (∫ ω, (productProcess B σ v₀ g t ω)^2 ∂P) ≤ C)
    (hforce : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) (T : ℝ),
      g s ω = a * primitive v₀ g s.toNNReal ω +
        b * pastValue φ (productProcess B σ v₀ g) (s-h) ω / factor s.toNNReal σ (B s.toNNReal ω)) :
    TendstoInMeasure P (fun n ω ↦ ∑ k ∈ Finset.range n,
      σ * productProcess B σ v₀ g (clock T n k) ω * (B (clock T n (k+1)) ω - B (clock T n k) ω))
      atTop (fun ω ↦ productProcess B σ v₀ g T ω - productProcess B σ v₀ g 0 ω -
        ∫ s in (0 : ℝ)..(T : ℝ), a * productProcess B σ v₀ g s.toNNReal ω +
          b * pastValue φ (productProcess B σ v₀ g) (s-h) ω) := by
  refine (product_ito_sums hB F hm hind σ v₀ g T hg hw hw₂ C hbound).congr_right ?_
  filter_upwards [hforce] with ω hω
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le T.coe_nonneg] at hs
  change factor s.toNNReal σ (B s.toNNReal ω) * g s ω =
    a * productProcess B σ v₀ g s.toNNReal ω +
      b * pastValue φ (productProcess B σ v₀ g) (s-h) ω
  rw [hω s hs]
  dsimp only [productProcess]
  field_simp [factor, Real.exp_ne_zero] <;> ring

end PHYS20911.BrownianIto

end

section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PHYS20911.BrownianIto

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The Itô isometry for left sums on a deterministic nondecreasing grid,
with square-integrable weights measurable at the left endpoint. -/
theorem brownian_weighted_isometry_filtered
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (F : Filtration ℝ≥0 mΩ)
    (hm : ∀ s, Measurable[F s] (B s))
    (hind : ∀ s : ℝ≥0, Indep
      (MeasurableSpace.comap (fun ω (u : ℝ≥0) ↦ B (s + u) ω - B s ω) inferInstance)
      (F s) P)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (W : ℕ → Ω → ℝ)
    (hw : ∀ k, Measurable[F (t k)] (W k))
    (hw₂ : ∀ k, MemLp (W k) 2 P) (n : ℕ) :
    MemLp (fun ω ↦ ∑ k ∈ Finset.range n, W k ω * (B (t (k + 1)) ω - B (t k) ω)) 2 P ∧
    (∫ ω, (∑ k ∈ Finset.range n, W k ω * (B (t (k + 1)) ω - B (t k) ω)) ^ 2 ∂P) =
      ∑ k ∈ Finset.range n, (∫ ω, (W k ω) ^ 2 ∂P) * ((t (k + 1) - t k : ℝ≥0) : ℝ) := by
  let : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let Fₙ : Filtration ℕ mΩ := ⟨fun k ↦ F (t k), F.mono'.comp ht, fun k ↦ F.le (t k)⟩
  let δ (k : ℕ) := t (k + 1) - t k
  let D (k : ℕ) (ω : Ω) := B (t (k + 1)) ω - B (t k) ω
  have heq (k : ℕ) : t k + δ k = t (k + 1) := add_tsub_cancel_of_le (ht (Nat.le_succ k))
  have law (k : ℕ) : HasLaw (D k) (gaussianReal 0 (δ k)) P := by
    simpa only [D, heq k] using (hB.shift (t k)).hasLaw_eval (δ k)
  have hd (k : ℕ) : Measurable[Fₙ (k + 1)] (D k) :=
    (hm (t (k + 1))).sub ((hm (t k)).mono (F.mono (ht (Nat.le_succ k))) le_rfl)
  have hd₂ (k : ℕ) : MemLp (D k) 2 P := (law k).memLp (memLp_id_gaussianReal 2)
  have hi (k : ℕ) (f : Ω → ℝ) (hf : Measurable[Fₙ k] f) : IndepFun f (D k) P := by
    have full : IndepFun f (fun ω (u : ℝ≥0) ↦ B (t k + u) ω - B (t k) ω) P :=
      (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_left (hind (t k)).symm hf.comap_le)
    simpa only [Function.comp_def, id_eq, D, heq k] using
      full.comp measurable_id (measurable_pi_apply (δ k))
  have hz (k : ℕ) : (∫ ω, D k ω ∂P) = 0 := by
    rw [(law k).integral_eq, integral_id_gaussianReal]
  have hsq (k : ℕ) : (∫ ω, (D k ω) ^ 2 ∂P) = (δ k : ℝ) := by
    rw [← variance_of_integral_eq_zero (law k).aemeasurable (hz k),
      (law k).variance_eq, variance_id_gaussianReal]
  constructor
  · apply memLp_finsetSum
    intro k _
    have hWm := (hw₂ k).aestronglyMeasurable
    have hDm := (hd₂ k).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq (hWm.mul hDm)).mpr
    have hsep : IndepFun (fun ω ↦ (W k ω) ^ 2) (fun ω ↦ (D k ω) ^ 2) P :=
      (hi k _ (hw k)).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have hint := hsep.integrable_mul ((memLp_two_iff_integrable_sq hWm).mp (hw₂ k))
      ((memLp_two_iff_integrable_sq hDm).mp (hd₂ k))
    simpa only [D, mul_pow, Pi.mul_def] using hint
  · refine (weighted_centered_isometry Fₙ W D hw hd hw₂ hd₂ hi hz n).trans ?_
    exact Finset.sum_congr rfl fun k _ ↦ congrArg (_ * ·) (hsq k)

end PHYS20911.BrownianIto

end

section

open MeasureTheory Filter Set intervalIntegral
open scoped NNReal Topology

namespace PHYS20911.BrownianIto

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {B : ℝ≥0 → Ω → ℝ} {a b σ : ℝ} {h : ℝ≥0} {X Y : ℝ → Ω → ℝ}

/-- The drift at a time, using the same real-time path for the state and its history. -/
noncomputable def delayDrift (a b : ℝ) (h : ℝ≥0) (X : ℝ → Ω → ℝ)
    (u : ℝ) (ω : Ω) : ℝ :=
  a * X u ω + b * X (u - (h : ℝ)) ω

/-- Left-point stochastic sum on the time window `[s, s + T]`. -/
noncomputable def delayStochasticSum (B : ℝ≥0 → Ω → ℝ) (σ : ℝ) (X : ℝ → Ω → ℝ)
    (s T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, σ * X (s + clock T n k : ℝ≥0) ω *
    (B (s + clock T n (k + 1)) ω - B (s + clock T n k) ω)

/-- Left-point ordinary drift sum on `[s, s + T]`. -/
noncomputable def delayDriftSum (a b : ℝ) (h : ℝ≥0) (X : ℝ → Ω → ℝ)
    (s T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, (T : ℝ) / n * delayDrift a b h X (s + clock T n k : ℝ≥0) ω

/-- The two sums in the left-point approximation to the solution increment. -/
noncomputable def delaySum (B : ℝ≥0 → Ω → ℝ) (a b σ : ℝ) (h : ℝ≥0)
    (X : ℝ → Ω → ℝ) (s T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  delayStochasticSum B σ X s T n ω + delayDriftSum a b h X s T n ω

/-- The stochastic sum converges on each deterministic window to the increment
minus the ordinary drift integral. -/
def SolvesItoDelay (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (a b σ : ℝ) (h : ℝ≥0)
    (X : ℝ → Ω → ℝ) : Prop :=
  ∀ s T : ℝ≥0, TendstoInMeasure P (delayStochasticSum B σ X s T) atTop
    (fun ω ↦ X (s + T : ℝ≥0) ω - X s ω -
      ∫ u in (s : ℝ)..((s + T : ℝ≥0) : ℝ), delayDrift a b h X u ω)

/-- The sum of the left-point stochastic and drift sums converges on each
deterministic window to the solution increment. -/
def SolvesSumDelay (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (a b σ : ℝ) (h : ℝ≥0)
    (X : ℝ → Ω → ℝ) : Prop :=
  ∀ s T : ℝ≥0, TendstoInMeasure P (delaySum B a b σ h X s T) atTop
    (fun ω ↦ X (s + T : ℝ≥0) ω - X s ω)

theorem measurable_delayStochasticSum (hB : ∀ u, Measurable (B u))
    (hX : ∀ u, Measurable (X u)) (s T : ℝ≥0) (n : ℕ) :
    Measurable (delayStochasticSum B σ X s T n) := by
  apply Finset.measurable_fun_sum
  intro k _
  exact ((hX _).const_mul σ).mul ((hB _).sub (hB _))

theorem measurable_delayDriftSum (hX : ∀ u, Measurable (X u)) (s T : ℝ≥0) (n : ℕ) :
    Measurable (delayDriftSum a b h X s T n) := by
  apply Finset.measurable_fun_sum
  intro k _
  exact (((hX _).const_mul a).add ((hX _).const_mul b)).const_mul _

theorem measurable_delaySum (hB : ∀ u, Measurable (B u)) (hX : ∀ u, Measurable (X u))
    (s T : ℝ≥0) (n : ℕ) : Measurable (delaySum B a b σ h X s T n) :=
  (measurable_delayStochasticSum hB hX s T n).add (measurable_delayDriftSum hX s T n)

private theorem left_quadrature_tendsto {f : ℝ → ℝ} {T : ℝ≥0}
    (hf : ContinuousOn f (Icc 0 (T : ℝ))) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, f (clock T n k) * ((T : ℝ) / n)) atTop
      (𝓝 (∫ u in (0 : ℝ)..(T : ℝ), f u)) := by
  let grid (n k : ℕ) : ℝ := clock T n k
  have hstart (n : ℕ) : grid n 0 = 0 := by simp [grid, clock]
  have hlast (n : ℕ) (hn : 0 < n) : grid n n = T := by simp [grid, clock_last T hn]
  have hmono (n : ℕ) : Monotone (grid n) :=
    fun _ _ hle ↦ by exact_mod_cast clock_mono T n hle
  have hstep (n k : ℕ) : grid n (k + 1) - grid n k = (T : ℝ) / n := by
    have he := congrArg NNReal.toReal (clock_diff T n k)
    simpa only [grid, NNReal.coe_sub (clock_mono T n (Nat.le_succ k)), NNReal.coe_div,
      NNReal.coe_natCast] using he
  have hmesh := tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)
  have hr := PHYS20911.Section32.right_quadrature_tendsto T.coe_nonneg hf
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) _) grid hstart hlast hmono (by
      intro δ hδ
      filter_upwards [hmesh.eventually (gt_mem_nhds hδ)] with n hn k _
      rwa [hstep])
  let rightSum (n : ℕ) := ∑ k ∈ Finset.range n, f (grid n (k + 1)) * ((T : ℝ) / n)
  have hright : Tendsto rightSum atTop (𝓝 (∫ u in (0 : ℝ)..(T : ℝ), f u)) := by
    simpa only [rightSum, intervalIntegral.integral_const, smul_eq_mul, mul_one, hstep,
      Pi.mul_apply] using hr
  have hboundary := tendsto_const_nhds (x := f T - f 0) |>.mul hmesh
  have hleft := hright.sub hboundary
  rw [mul_zero, sub_zero] at hleft
  apply hleft.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change rightSum n - (f T - f 0) * ((T : ℝ) / n) =
    ∑ k ∈ Finset.range n, f (grid n k) * ((T : ℝ) / n)
  have htel : rightSum n - (∑ k ∈ Finset.range n, f (grid n k) * ((T : ℝ) / n)) =
      (f T - f 0) * ((T : ℝ) / n) := by
    dsimp only [rightSum]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    rw [← Finset.sum_mul, Finset.sum_range_sub (fun k ↦ f (grid n k)) n, hlast n hn, hstart]
  linarith

omit [MeasurableSpace Ω] in
/-- Continuous paths turn the left-point drift sums into the ordinary integral. -/
theorem delayDriftSum_tendsto (s T : ℝ≥0) {ω : Ω}
    (hc : ContinuousOn (fun u ↦ X u ω) (Ici (-(h : ℝ)))) :
    Tendsto (fun n ↦ delayDriftSum a b h X s T n ω) atTop
      (𝓝 (∫ u in (s : ℝ)..((s + T : ℝ≥0) : ℝ), delayDrift a b h X u ω)) := by
  let f (z : ℝ) := delayDrift a b h X ((s : ℝ) + z) ω
  have hf : ContinuousOn f (Icc 0 (T : ℝ)) := by
    have hcurrent : ContinuousOn (fun z : ℝ ↦ X ((s : ℝ) + z) ω) (Icc 0 (T : ℝ)) :=
      hc.comp (continuous_const.add continuous_id).continuousOn (by
        intro z hz
        exact show -(h : ℝ) ≤ (s : ℝ) + z from by
          linarith [s.coe_nonneg, h.coe_nonneg, hz.1])
    have hdelayed : ContinuousOn (fun z : ℝ ↦ X ((s : ℝ) + z - (h : ℝ)) ω)
        (Icc 0 (T : ℝ)) :=
      hc.comp ((continuous_const.add continuous_id).sub continuous_const).continuousOn (by
        intro z hz
        exact show -(h : ℝ) ≤ (s : ℝ) + z - (h : ℝ) from by
          linarith [s.coe_nonneg, hz.1])
    exact (hcurrent.const_mul a).add (hdelayed.const_mul b)
  have hq := left_quadrature_tendsto hf
  have hshift : (∫ z in (0 : ℝ)..(T : ℝ), f z) =
      ∫ u in (s : ℝ)..((s + T : ℝ≥0) : ℝ), delayDrift a b h X u ω := by
    simpa only [f, NNReal.coe_add, add_zero] using
      intervalIntegral.integral_comp_add_left (fun u ↦ delayDrift a b h X u ω)
        (a := 0) (b := (T : ℝ)) (s : ℝ)
  rw [hshift] at hq
  simpa only [delayDriftSum, f, NNReal.coe_add, mul_comm ((T : ℝ) / _)] using hq

private theorem inMeasure_add [IsFiniteMeasure P] {S A : ℕ → Ω → ℝ} {L J : Ω → ℝ}
    (hS : TendstoInMeasure P S atTop L) (hA : TendstoInMeasure P A atTop J) :
    TendstoInMeasure P (fun n ω ↦ S n ω + A n ω) atTop (fun ω ↦ L ω + J ω) := by
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hS' := tendstoInMeasure_iff_measureReal_norm.mp hS (ε / 2) hhalf
  have hA' := tendstoInMeasure_iff_measureReal_norm.mp hA (ε / 2) hhalf
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg)
    (g := fun n ↦ P.real {ω | ε / 2 ≤ ‖S n ω - L ω‖} + P.real {ω | ε / 2 ≤ ‖A n ω - J ω‖})
    ?_ (by simpa only [add_zero] using hS'.add hA')
  apply Eventually.of_forall
  intro n
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  by_contra hmiss
  have h1 : ‖S n ω - L ω‖ < ε / 2 := lt_of_not_ge (fun hh ↦ hmiss (Or.inl hh))
  have h2 : ‖A n ω - J ω‖ < ε / 2 := lt_of_not_ge (fun hh ↦ hmiss (Or.inr hh))
  have hbad : ε ≤ ‖S n ω + A n ω - (L ω + J ω)‖ := hω
  rw [show S n ω + A n ω - (L ω + J ω) = (S n ω - L ω) + (A n ω - J ω) by ring] at hbad
  linarith [norm_add_le (S n ω - L ω) (A n ω - J ω)]

private theorem inMeasure_neg [IsFiniteMeasure P] {S : ℕ → Ω → ℝ} {L : Ω → ℝ}
    (hS : TendstoInMeasure P S atTop L) :
    TendstoInMeasure P (fun n ω ↦ -S n ω) atTop (fun ω ↦ -L ω) := by
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro ε hε
  simpa only [neg_sub_neg, norm_sub_rev] using
    tendstoInMeasure_iff_measureReal_norm.mp hS ε hε

/-- For continuous sample paths, adding the ordinary drift sums to the
stochastic sums recovers the solution increment in probability. -/
theorem SolvesItoDelay.to_sum [IsFiniteMeasure P] (hIto : SolvesItoDelay P B a b σ h X)
    (hX : ∀ u, Measurable (X u))
    (hpaths : ∀ᵐ ω ∂P, ContinuousOn (fun u ↦ X u ω) (Ici (-(h : ℝ)))) :
    SolvesSumDelay P B a b σ h X := by
  intro s T
  have hdrift : TendstoInMeasure P (delayDriftSum a b h X s T) atTop
      (fun ω ↦ ∫ u in (s : ℝ)..((s + T : ℝ≥0) : ℝ), delayDrift a b h X u ω) := by
    apply tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (measurable_delayDriftSum (a := a) (b := b) (h := h) hX s T n).aestronglyMeasurable)
    filter_upwards [hpaths] with ω hw
    exact delayDriftSum_tendsto s T hw
  unfold delaySum
  simpa only [sub_add_cancel] using inMeasure_add (hIto s T) hdrift

/-- Subtracting solutions driven by the same noise gives another solution in
the left-point sum sense. -/
theorem SolvesSumDelay.sub [IsFiniteMeasure P]
    (hX : SolvesSumDelay P B a b σ h X) (hY : SolvesSumDelay P B a b σ h Y) :
    SolvesSumDelay P B a b σ h (fun u ω ↦ X u ω - Y u ω) := by
  intro s T
  refine (inMeasure_add (hX s T) (inMeasure_neg (hY s T))).congr ?_ ?_
  · intro n
    apply Eventually.of_forall
    intro ω
    have hstoch : delayStochasticSum B σ (fun u ω ↦ X u ω - Y u ω) s T n ω =
        delayStochasticSum B σ X s T n ω - delayStochasticSum B σ Y s T n ω := by
      unfold delayStochasticSum
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdrift : delayDriftSum a b h (fun u ω ↦ X u ω - Y u ω) s T n ω =
        delayDriftSum a b h X s T n ω - delayDriftSum a b h Y s T n ω := by
      unfold delayDriftSum
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by unfold delayDrift; ring
    simp only [delaySum, hstoch, hdrift]
    ring
  · apply Eventually.of_forall
    intro ω
    ring

end PHYS20911.BrownianIto

end

section

/-! Localizing the finite-grid energy estimate gives pathwise uniqueness
without requiring a moment of the initial history or of arbitrary solutions. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace PHYS20911.BrownianIto

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Check the path at the endpoint and at all nonnegative rationals in the
past. On continuous paths this is the event that the past stayed bounded. -/
def goodPast (X : ℝ → Ω → ℝ) (L : ℝ) (t : ℝ≥0) : Set Ω :=
  {ω | |X t ω| ≤ L ∧ ∀ q : ℚ, (q : ℝ) ∈ Icc 0 (t : ℝ) → |X q ω| ≤ L}

private theorem measurable_goodPast (F : Filtration ℝ≥0 mΩ) {X : ℝ → Ω → ℝ}
    (adapted : ∀ t : ℝ≥0, Measurable[F t] (X t)) (L : ℝ) (t : ℝ≥0) :
    MeasurableSet[F t] (goodPast X L t) := by
  have he : goodPast X L t =
      {ω | |X t ω| ≤ L} ∩ ⋂ q : ℚ, {ω | (q : ℝ) ∈ Icc 0 (t : ℝ) → |X q ω| ≤ L} := by
    ext ω
    simp [goodPast]
  rw [he]
  refine ((continuous_abs.measurable.comp (adapted t)) measurableSet_Iic).inter (MeasurableSet.iInter fun q => ?_)
  by_cases hq : (q : ℝ) ∈ Icc 0 (t : ℝ)
  · have hc : ((q : ℝ).toNNReal : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq.1
    have hle : (q : ℝ).toNNReal ≤ t := by exact_mod_cast hc.trans_le hq.2
    have hh := (continuous_abs.measurable.comp
      ((adapted (q : ℝ).toNNReal).mono (F.mono hle) le_rfl)) (measurableSet_Iic (a := L))
    change MeasurableSet[F t] {ω | |X ((q : ℝ).toNNReal : ℝ) ω| ≤ L} at hh
    rw [hc] at hh
    simpa only [hq, true_implies] using hh
  · simp [hq]

omit mΩ in
private theorem goodPast_iff_continuous {X : ℝ → Ω → ℝ} {ω : Ω} {L : ℝ} {t : ℝ≥0}
    (hc : ContinuousOn (fun u => X u ω) (Ici 0)) :
    ω ∈ goodPast X L t ↔ ∀ u ∈ Icc (0 : ℝ) (t : ℝ), |X u ω| ≤ L := by
  refine ⟨?_, fun hu => ⟨hu t ⟨t.coe_nonneg, le_rfl⟩, fun q hq => hu q hq⟩⟩
  intro hw u hu
  rcases eq_or_lt_of_le t.coe_nonneg with h0 | hp
  · have hut : u = (t : ℝ) := le_antisymm hu.2 (h0 ▸ hu.1)
    rw [hut]
    exact hw.1
  have hclosed : IsClosed {v | v ∈ Icc (0 : ℝ) (t : ℝ) ∧ |X v ω| ≤ L} :=
    ((hc.mono Icc_subset_Ici_self).abs).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hsubset : Icc (0 : ℝ) (t : ℝ) ∩ range Rat.cast ⊆
      {v | v ∈ Icc (0 : ℝ) (t : ℝ) ∧ |X v ω| ≤ L} := by
    rintro v ⟨hv, q, rfl⟩
    exact ⟨hv, hw.2 q hv⟩
  have hdense := closure_ordConnected_inter_rat (s := Icc (0 : ℝ) (t : ℝ))
    ordConnected_Icc ⟨0, left_mem_Icc.mpr hp.le, t, right_mem_Icc.mpr hp.le, hp.ne⟩
  rw [isClosed_Icc.closure_eq] at hdense
  have hu' := hclosed.closure_subset_iff.mpr hsubset (hdense.symm ▸ hu)
  exact hu'.2

omit mΩ in
private theorem goodPast_mono {X : ℝ → Ω → ℝ} {ω : Ω} {L : ℝ} {s t : ℝ≥0}
    (hc : ContinuousOn (fun u => X u ω) (Ici 0)) (hst : s ≤ t)
    (ht : ω ∈ goodPast X L t) : ω ∈ goodPast X L s := by
  apply (goodPast_iff_continuous hc).2
  intro u hu
  exact (goodPast_iff_continuous hc).1 ht u ⟨hu.1, hu.2.trans (by exact_mod_cast hst)⟩

private theorem integral_sq_le_of_tendsto [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hlim : TendstoInMeasure P f atTop g)
    (hfi : ∀ n, Integrable (fun ω => (f n ω)^2) P)
    (hgi : Integrable (fun ω => (g ω)^2) P)
    (hbound : ∀ᶠ n in atTop, (∫ ω, (f n ω)^2 ∂P) ≤ C) :
    (∫ ω, (g ω)^2 ∂P) ≤ C := by
  obtain ⟨ns, hns, ha⟩ := hlim.exists_seq_tendsto_ae
  let e (n : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal ((f (ns n) ω)^2)
  have heq : (fun ω => ENNReal.ofReal ((g ω)^2)) =ᵐ[P] fun ω =>
      liminf (fun n => e n ω) atTop := by
    filter_upwards [ha] with ω hw
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hw.pow 2)).liminf_eq.symm
  have hn : ∀ n, AEMeasurable (e n) P :=
    fun n => (hfi (ns n)).aemeasurable.ennreal_ofReal
  have hEn : ∀ᶠ n in atTop, (∫⁻ ω, e n ω ∂P) ≤ ENNReal.ofReal C := by
    filter_upwards [hns.tendsto_atTop.eventually hbound] with n h
    rw [show (∫⁻ ω, e n ω ∂P) = ENNReal.ofReal (∫ ω, (f (ns n) ω)^2 ∂P) from
      (ofReal_integral_eq_lintegral_ofReal (hfi (ns n)) (ae_of_all _ fun _ => sq_nonneg _)).symm]
    exact ENNReal.ofReal_le_ofReal h
  rw [← ENNReal.ofReal_le_ofReal_iff hC,
    ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun _ => sq_nonneg _), lintegral_congr_ae heq]
  exact (lintegral_liminf_le' hn).trans (liminf_le_of_frequently_le' hEn.frequently)

private noncomputable def homogeneousGrid (B : ℝ≥0 → Ω → ℝ) (a σ : ℝ)
    (Y : ℝ≥0 → Ω → ℝ) (s T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  a * ((T : ℝ)/n) * (∑ k ∈ Finset.range n, Y (s+clock T n k) ω) +
    σ * ∑ k ∈ Finset.range n, Y (s+clock T n k) ω *
      (B (s+clock T n (k+1)) ω - B (s+clock T n k) ω)

omit mΩ in
private theorem sq_grid_sum_le (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, f k)^2 ≤ (n:ℝ) * ∑ k ∈ Finset.range n, (f k)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    let A := ∑ k ∈ Finset.range n, f k
    let Q := ∑ k ∈ Finset.range n, (f k)^2
    change A^2 ≤ (n:ℝ)*Q at ih
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
    change (A+f n)^2 ≤ ((n:ℝ)+1)*(Q+(f n)^2)
    apply (mul_le_mul_iff_right₀ hn').mp
    nlinarith only [mul_le_mul_of_nonneg_right ih (show 0 ≤ (n:ℝ)+1 by positivity),
      sq_nonneg (A-(n:ℝ)*f n)]

private theorem localizedGrid_bound (F : Filtration ℝ≥0 mΩ) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (bm : ∀ t, Measurable[F t] (B t))
    (bi : ∀ t : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω (u : ℝ≥0) => B (t+u) ω - B t ω) inferInstance) (F t) P)
    {Y : ℝ≥0 → Ω → ℝ} (ym : ∀ t, Measurable[F t] (Y t))
    (yl : ∀ t, MemLp (Y t) 2 P) {M : ℝ}
    (a σ : ℝ) (s T : ℝ≥0) {n : ℕ} (hn : 0 < n)
    (hy : ∀ u ∈ Icc s (s+T), (∫ ω, (Y u ω)^2 ∂P) ≤ M) :
    Integrable (fun ω => (homogeneousGrid B a σ Y s T n ω)^2) P ∧
      (∫ ω, (homogeneousGrid B a σ Y s T n ω)^2 ∂P) ≤
        (2*a^2*(T:ℝ)^2 + 2*σ^2*(T:ℝ))*M := by
  let : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let t (i : ℕ) := s + clock T n i
  have ht : Monotone t := fun _ _ h => add_le_add_right (clock_mono T n h) s
  have htm (k : ℕ) (hk : k ∈ Finset.range n) : t k ∈ Icc s (s+T) :=
    ⟨le_self_add, add_le_add_right ((clock_mono T n (Finset.mem_range.mp hk).le).trans_eq
      (clock_last T hn)) s⟩
  have hdif (k : ℕ) : t (k+1) - t k = T / (n : ℝ≥0) := by
    simp only [t, add_tsub_add_eq_tsub_left, clock_diff]
  let d : ℝ := (T : ℝ)/n
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hdn : (n : ℝ) * d = T := by dsimp [d]; field_simp
  let A (ω : Ω) := a*d*(∑ k ∈ Finset.range n, Y (t k) ω)
  let S (ω : Ω) := ∑ k ∈ Finset.range n, Y (t k) ω * (B (t (k+1)) ω - B (t k) ω)
  let N (ω : Ω) := σ * S ω
  have hY (k : ℕ) : Integrable (fun ω => (Y (t k) ω)^2) P :=
    (memLp_two_iff_integrable_sq (yl _).aestronglyMeasurable).mp (yl _)
  have hAL : MemLp A 2 P := (memLp_finsetSum _ (fun k _ => yl (t k))).const_mul (a*d)
  have hAint := (memLp_two_iff_integrable_sq hAL.aestronglyMeasurable).mp hAL
  have hA : (∫ ω, (A ω)^2 ∂P) ≤ a^2*(T:ℝ)^2*M := by
    calc
      _ ≤ ∫ ω, ((a*d)^2*n)*(∑ k ∈ Finset.range n, (Y (t k) ω)^2) ∂P := by
        apply integral_mono hAint ((integrable_finsetSum _ fun k _ => hY k).const_mul _)
        intro ω
        have hcs := sq_grid_sum_le (fun k => Y (t k) ω) n
        dsimp only [A]
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((a*d)^2*n)*(∑ k ∈ Finset.range n, ∫ ω, (Y (t k) ω)^2 ∂P) := by
        rw [integral_const_mul, integral_finsetSum _ (fun k _ => hY k)]
      _ ≤ ((a*d)^2*n)*((n:ℝ)*M) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc _ ≤ ∑ _k ∈ Finset.range n, M := Finset.sum_le_sum fun k hk => hy (t k) (htm k hk)
          _ = _ := by simp
      _ = _ := by
        calc _ = a^2*((n:ℝ)*d)^2*M := by ring
          _ = _ := by rw [hdn]
  obtain ⟨hSL,hS⟩ := brownian_weighted_isometry_filtered hB F bm bi t ht (fun k => Y (t k))
    (fun k => ym (t k)) (fun k => yl (t k)) n
  have hNL : MemLp N 2 P := hSL.const_mul σ
  have hNint := (memLp_two_iff_integrable_sq hNL.aestronglyMeasurable).mp hNL
  have hN : (∫ ω, (N ω)^2 ∂P) ≤ σ^2*(T:ℝ)*M := by
    calc
      _ = σ^2 * ∑ k ∈ Finset.range n, (∫ ω, (Y (t k) ω)^2 ∂P) * d := by
        dsimp only [N]
        simp_rw [mul_pow, integral_const_mul]
        congr 1
        change (∫ ω, (S ω)^2 ∂P) = _
        rw [hS]
        simp only [hdif, NNReal.coe_div, NNReal.coe_natCast, d]
      _ ≤ σ^2 * ((n:ℝ)*(M*d)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        calc _ ≤ ∑ _k ∈ Finset.range n, M*d :=
                Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hy (t k) (htm k hk)) (by dsimp [d]; positivity)
          _ = _ := by simp
      _ = _ := by
        calc _ = σ^2*((n:ℝ)*d)*M := by ring
          _ = _ := by rw [hdn]
  have hG : MemLp (homogeneousGrid B a σ Y s T n) 2 P := hAL.add hNL
  refine ⟨(memLp_two_iff_integrable_sq hG.aestronglyMeasurable).mp hG, ?_⟩
  calc
    _ ≤ ∫ ω, 2*(A ω)^2 + 2*(N ω)^2 ∂P := by
      apply integral_mono ((memLp_two_iff_integrable_sq hG.aestronglyMeasurable).mp hG)
        ((hAint.const_mul 2).add (hNint.const_mul 2))
      intro ω
      change (A ω + N ω)^2 ≤ 2*(A ω)^2 + 2*(N ω)^2
      nlinarith [sq_nonneg (A ω-N ω)]
    _ ≤ _ := by
      rw [integral_add (hAint.const_mul 2) (hNint.const_mul 2), integral_const_mul, integral_const_mul]
      linarith

/-- An arbitrary continuous homogeneous solution with zero initial value
vanishes on a sufficiently short interval. The moment contraction is applied
only to the bounded, adapted history truncations. -/
private theorem short_homogeneous_unique (F : Filtration ℝ≥0 mΩ) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (bm : ∀ t, Measurable[F t] (B t))
    (bi : ∀ t : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω (u : ℝ≥0) => B (t+u) ω - B t ω) inferInstance) (F t) P)
    {X : ℝ → Ω → ℝ} (xm : ∀ t : ℝ≥0, Measurable[F t] (X t))
    (xc : ∀ᵐ ω ∂P, ContinuousOn (fun u => X u ω) (Ici 0))
    {a σ : ℝ} {s δ : ℝ≥0} (hs : 2*a^2*(δ:ℝ)^2 + 2*σ^2*(δ:ℝ) < 1)
    (happrox : ∀ T ≤ δ, TendstoInMeasure P (homogeneousGrid B a σ (fun u => X u) s T)
      atTop (X (s+T : ℝ≥0))) :
    ∀ T ≤ δ, ∀ᵐ ω ∂P, X (s+T : ℝ≥0) ω = 0 := by
  let : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let θ := 2*a^2*(δ:ℝ)^2 + 2*σ^2*(δ:ℝ)
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have all_cutoffs (L : ℕ) :
      ∀ T ≤ δ, ∀ᵐ ω ∂P, (goodPast X L (s+T)).indicator (X (s+T : ℝ≥0)) ω = 0 := by
    let Y (u : ℝ≥0) := (goodPast X L u).indicator (X u)
    have ym (u : ℝ≥0) : Measurable[F u] (Y u) :=
      (xm u).indicator (measurable_goodPast F xm L u)
    have ybound (u : ℝ≥0) (ω : Ω) : ‖Y u ω‖ ≤ L := by
      by_cases hw : ω ∈ goodPast X L u
      · simpa only [Y, indicator_of_mem hw, Real.norm_eq_abs] using hw.1
      · simp [Y, indicator_of_notMem hw]
    have yl (u : ℝ≥0) : MemLp (Y u) 2 P :=
      MemLp.of_bound ((ym u).mono (F.le u) le_rfl).aestronglyMeasurable _ (ae_of_all _ (ybound u))
    let m (u : ℝ≥0) := ∫ ω, (Y u ω)^2 ∂P
    have hint (u : ℝ≥0) : Integrable (fun ω => (Y u ω)^2) P :=
      (memLp_two_iff_integrable_sq (yl u).aestronglyMeasurable).mp (yl u)
    have hbase (u : ℝ≥0) : m u ≤ (L:ℝ)^2 := by
      calc m u ≤ ∫ _ω : Ω, (L:ℝ)^2 ∂P := by
            apply integral_mono (hint u) (integrable_const _)
            intro ω
            simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg (Y u ω))
              (ybound u ω) 2
        _ = _ := by simp
    have contraction (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ u ∈ Icc s (s+δ), m u ≤ M) :
        ∀ u ∈ Icc s (s+δ), m u ≤ θ*M := by
      rintro u ⟨hsu,hud⟩
      let T := u-s
      have hu : s+T = u := add_tsub_cancel_of_le hsu
      have hT : T ≤ δ := by
        rw [← hu] at hud
        exact (add_le_add_iff_left s).mp hud
      rw [← hu]
      let G (n : ℕ) := (goodPast X L (s+T)).indicator (homogeneousGrid B a σ Y s T n)
      have hGlim : TendstoInMeasure P G atTop (Y (s+T)) := by
        apply ((happrox T hT).indicator (goodPast X L (s+T))).congr_left
        intro n
        filter_upwards [xc] with ω hw
        by_cases hb : ω ∈ goodPast X L (s+T)
        · simp only [G, indicator_of_mem hb, homogeneousGrid]
          have he (k : ℕ) (hk : k ∈ Finset.range n) :
              Y (s+clock T n k) ω = X (s+clock T n k : ℝ≥0) ω := by
            have hn := (Nat.zero_le k).trans_lt (Finset.mem_range.mp hk)
            have hle := (clock_mono T n (Finset.mem_range.mp hk).le).trans_eq (clock_last T hn)
            exact indicator_of_mem (goodPast_mono hw (add_le_add_right hle s) hb) _
          rw [Finset.sum_congr rfl fun k hk => (he k hk).symm,
            Finset.sum_congr rfl fun k hk => congrArg (· * _) (he k hk).symm]
        · simp [G, hb]
      have hGpow (n : ℕ) : (fun ω => (G n ω)^2) =
          (goodPast X L (s+T)).indicator (fun ω => (homogeneousGrid B a σ Y s T n ω)^2) := by
        funext ω
        by_cases hb : ω ∈ goodPast X L (s+T) <;> simp [G, hb]
      have hGe (n : ℕ) (hn : 0 < n) := localizedGrid_bound F hB bm bi ym yl a σ s T hn
        (fun v hv => hbound v ⟨hv.1, hv.2.trans (add_le_add_right hT s)⟩)
      have hGint (n : ℕ) : Integrable (fun ω => (G n ω)^2) P := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · have hz : homogeneousGrid B a σ Y s T 0 = 0 := by
            funext ω
            simp [homogeneousGrid]
          simp [G, hz]
        · rw [hGpow]
          have hset : MeasurableSet[F (s+T)] (goodPast X L (s+T)) := measurable_goodPast F xm L _
          exact (hGe n hn).1.indicator (F.le (s+T) _ hset)
      apply integral_sq_le_of_tendsto (mul_nonneg hθ hM) hGlim hGint (hint (s+T))
      filter_upwards [eventually_gt_atTop 0] with n hn
      refine (integral_mono (hGint n) (hGe n hn).1 ?_).trans ((hGe n hn).2.trans ?_)
      · intro ω
        rw [hGpow]
        by_cases hb : ω ∈ goodPast X L (s+T) <;> simp [hb, sq_nonneg]
      · have htR : (T:ℝ) ≤ δ := by exact_mod_cast hT
        have hsq := pow_le_pow_left₀ T.coe_nonneg htR 2
        apply mul_le_mul_of_nonneg_right _ hM
        dsimp [θ]
        gcongr
    have hall (n : ℕ) : ∀ u ∈ Icc s (s+δ), m u ≤ θ^n*(L:ℝ)^2 := by
      induction n with
      | zero => intro u _; simpa using hbase u
      | succ n ih =>
        convert contraction _ (by positivity : 0 ≤ θ^n * (L:ℝ)^2) ih using 3
        rw [pow_succ]
        ring
    intro T hT
    have ht : s+T ∈ Icc s (s+δ) := ⟨le_self_add, add_le_add_right hT s⟩
    have hm : m (s+T) = 0 := by
      apply le_antisymm _ (integral_nonneg (fun _ => sq_nonneg _))
      have hlim : Tendsto (fun n : ℕ => θ^n * (L:ℝ)^2) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ hs).mul_const ((L:ℝ)^2)
      exact ge_of_tendsto' hlim (fun n => hall n (s+T) ht)
    have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (hint (s+T))).mp hm
    filter_upwards [hz] with ω hw
    exact sq_eq_zero_iff.mp (show (Y (s+T) ω)^2 = 0 from hw)
  intro T hT
  filter_upwards [xc, ae_all_iff.2 (fun L => all_cutoffs L T hT)] with ω hw ha
  have hc : ContinuousOn (fun u => |X u ω|) (Icc (0:ℝ) ((s+T : ℝ≥0):ℝ)) :=
    (hw.mono Icc_subset_Ici_self).abs
  obtain ⟨U, hU⟩ := isCompact_Icc.bddAbove_image hc
  obtain ⟨L,hL⟩ := exists_nat_ge U
  have hb : ω ∈ goodPast X L (s+T) := (goodPast_iff_continuous hw).2 (fun u hu =>
    (hU (mem_image_of_mem _ hu)).trans hL)
  simpa only [indicator_of_mem hb] using ha L

private theorem exists_short_step (a σ : ℝ) (h : ℝ≥0) (hh : 0 < h) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ h ∧ 2*a^2*(δ:ℝ)^2 + 2*σ^2*(δ:ℝ) < 1 := by
  let c := 2*a^2 + 2*σ^2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let r : ℝ := 1/(2*(c+1))
  have hr : 0 < r := by dsimp [r]; positivity
  let δ : ℝ≥0 := min h (min 1 r.toNNReal)
  have hδ : 0 < δ := lt_min hh (lt_min zero_lt_one (Real.toNNReal_pos.mpr hr))
  have hδ1 : (δ:ℝ) ≤ 1 := by
    have h₁ : δ ≤ (1:ℝ≥0) :=
      (min_le_right h (min 1 r.toNNReal)).trans (min_le_left (1:ℝ≥0) r.toNNReal)
    exact_mod_cast h₁
  have hδr : (δ:ℝ) ≤ r := by
    rw [← Real.coe_toNNReal _ hr.le]
    have h₁ : δ ≤ r.toNNReal :=
      (min_le_right h (min 1 r.toNNReal)).trans (min_le_right (1:ℝ≥0) r.toNNReal)
    exact_mod_cast h₁
  refine ⟨δ,hδ,min_le_left _ _,?_⟩
  calc
    _ ≤ c*(δ:ℝ) := by
      dsimp [c]
      nlinarith [mul_nonneg (sq_nonneg a) (mul_nonneg δ.coe_nonneg (sub_nonneg.mpr hδ1))]
    _ ≤ c*r := mul_le_mul_of_nonneg_left hδr hc
    _ < 1 := by
      dsimp [r]
      rw [mul_one_div]
      exact (div_lt_one (by positivity)).mpr (by linarith)

private theorem zero_on_next_interval (F : Filtration ℝ≥0 mΩ) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (bm : ∀ t, Measurable[F t] (B t))
    (bi : ∀ t : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω (u : ℝ≥0) => B (t+u) ω - B t ω) inferInstance) (F t) P)
    {X : ℝ → Ω → ℝ} (xm : ∀ t : ℝ≥0, Measurable[F t] (X t))
    (xc : ∀ᵐ ω ∂P, ContinuousOn (fun u => X u ω) (Ici 0))
    {a b σ : ℝ} {h s δ : ℝ≥0} (hs : 2*a^2*(δ:ℝ)^2 + 2*σ^2*(δ:ℝ) < 1) (hδ : δ ≤ h)
    (sol : SolvesSumDelay P B a b σ h X)
    (past_zero : ∀ u ∈ Icc (-(h:ℝ)) (s:ℝ), ∀ᵐ ω ∂P, X u ω = 0) :
    ∀ T ≤ δ, ∀ᵐ ω ∂P, X (s+T : ℝ≥0) ω = 0 := by
  apply short_homogeneous_unique F hB bm bi xm xc hs
  intro T hT
  refine (sol s T).congr ?_ ?_
  · intro n
    have hdelay : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range n,
        X (((s+clock T n k : ℝ≥0):ℝ)-h) ω = 0 := by
      rw [ae_all_iff]
      intro k
      by_cases hk : k ∈ Finset.range n
      · have hk' := Finset.mem_range.mp hk
        have hck : clock T n k ≤ T :=
          (clock_mono T n hk'.le).trans_eq (clock_last T ((Nat.zero_le k).trans_lt hk'))
        have hcKh : (clock T n k : ℝ) ≤ h := by exact_mod_cast hck.trans (hT.trans hδ)
        have hnon := (s+clock T n k).coe_nonneg
        have hm : (((s+clock T n k : ℝ≥0):ℝ)-h) ∈ Icc (-(h:ℝ)) (s:ℝ) := by
          push_cast at hnon ⊢
          exact ⟨by linarith, by linarith⟩
        filter_upwards [past_zero _ hm] with ω hw _
        exact hw
      · simp [hk]
    filter_upwards [hdelay] with ω hw
    unfold delaySum delayDriftSum delayStochasticSum homogeneousGrid
    have hd : (∑ k ∈ Finset.range n, (T:ℝ)/n *
        delayDrift a b h X (s+clock T n k : ℝ≥0) ω) =
        a * ((T:ℝ)/n) * ∑ k ∈ Finset.range n, X (s+clock T n k : ℝ≥0) ω := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      unfold delayDrift
      rw [hw k hk]
      ring
    have hs' : (∑ k ∈ Finset.range n, σ * X (s+clock T n k : ℝ≥0) ω *
        (B (s+clock T n (k+1)) ω - B (s+clock T n k) ω)) =
        σ * ∑ k ∈ Finset.range n, X (s+clock T n k : ℝ≥0) ω *
          (B (s+clock T n (k+1)) ω - B (s+clock T n k) ω) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    rw [hd, hs']
    exact add_comm _ _
  · filter_upwards [past_zero s ⟨by linarith [s.coe_nonneg, h.coe_nonneg], le_rfl⟩] with ω hw
    change X (s+T : ℝ≥0) ω - X s ω = X (s+T : ℝ≥0) ω
    simp [hw]

/-- Pathwise uniqueness for the scalar delay equation defined by left-point
Itô sums. Brownian increments must be independent of the past in the common
filtration. Initial histories can be random and need no finite moment. -/
theorem solvesSumDelay_pathwise_unique (F : Filtration ℝ≥0 mΩ) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (bm : ∀ t, Measurable[F t] (B t))
    (bi : ∀ t : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω (u : ℝ≥0) => B (t+u) ω - B t ω) inferInstance) (F t) P)
    {a b σ : ℝ} {h : ℝ≥0} (hh : 0 < h) {X Y : ℝ → Ω → ℝ}
    (xm : ∀ t : ℝ≥0, Measurable[F t] (X t)) (ym : ∀ t : ℝ≥0, Measurable[F t] (Y t))
    (xc : ∀ᵐ ω ∂P, ContinuousOn (fun u => X u ω) (Ici (-(h:ℝ))))
    (yc : ∀ᵐ ω ∂P, ContinuousOn (fun u => Y u ω) (Ici (-(h:ℝ))))
    (xsol : SolvesSumDelay P B a b σ h X) (ysol : SolvesSumDelay P B a b σ h Y)
    (hist : ∀ᵐ ω ∂P, ∀ u ∈ Icc (-(h:ℝ)) 0, X u ω = Y u ω) :
    ∀ᵐ ω ∂P, ∀ u ∈ Ici (-(h:ℝ)), X u ω = Y u ω := by
  let : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let Z (u : ℝ) (ω : Ω) := X u ω - Y u ω
  have zm (t : ℝ≥0) : Measurable[F t] (Z t) := (xm t).sub (ym t)
  have zc : ∀ᵐ ω ∂P, ContinuousOn (fun u => Z u ω) (Ici 0) := by
    filter_upwards [xc,yc] with ω hx hy
    exact (hx.sub hy).mono (Ici_subset_Ici.mpr (neg_nonpos.mpr h.coe_nonneg))
  have zs : SolvesSumDelay P B a b σ h Z := xsol.sub ysol
  obtain ⟨δ,δpos,δh,δsmall⟩ := exists_short_step a σ h hh
  have hz (n : ℕ) : ∀ u ∈ Icc (-(h:ℝ)) ((n:ℝ)*(δ:ℝ)), ∀ᵐ ω ∂P, Z u ω = 0 := by
    induction n with
    | zero =>
      intro u hu
      filter_upwards [hist] with ω hw
      exact sub_eq_zero.mpr (hw u (by simpa using hu))
    | succ n ih =>
      intro u hu
      let s : ℝ≥0 := (n:ℝ≥0)*δ
      have hsc : (s:ℝ) = n*(δ:ℝ) := by simp [s]
      have huu : u ≤ (s:ℝ)+(δ:ℝ) := by
        have h1 := hu.2
        push_cast at h1
        rw [hsc]
        linarith
      by_cases q : u ≤ (s:ℝ)
      · exact ih u ⟨hu.1, by simpa only [hsc] using q⟩
      · let T := (u-(s:ℝ)).toNNReal
        have hT : (T:ℝ) = u-(s:ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr (le_of_not_ge q))
        have hTd : T ≤ δ := by exact_mod_cast (show (T:ℝ) ≤ δ by rw [hT]; linarith)
        have hST : ((s+T : ℝ≥0):ℝ) = u := by push_cast; rw [hT]; ring
        have hh' := zero_on_next_interval (s := s) F hB bm bi zm zc δsmall δh zs
          (fun v hv => ih v (by simpa only [hsc] using hv)) T hTd
        rwa [hST] at hh'
  have hmarg (u : ℝ) (hu : -(h:ℝ) ≤ u) : ∀ᵐ ω ∂P, Z u ω = 0 := by
    obtain ⟨n, hn⟩ := exists_nat_ge (u/(δ:ℝ))
    have hδr : 0 < (δ:ℝ) := by exact_mod_cast δpos
    exact hz n u ⟨hu, (div_le_iff₀ hδr).mp hn⟩
  have rat_zero : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 ≤ (q:ℝ) → Z q ω = 0 := by
    rw [ae_all_iff]
    intro q
    by_cases q0 : 0 ≤ (q:ℝ)
    · filter_upwards [hmarg q ((neg_nonpos.mpr h.coe_nonneg).trans q0)] with ω hw _
      exact hw
    · simp [q0]
  filter_upwards [hist, zc, rat_zero] with ω hp hc hr u hu
  by_cases hu0 : 0 ≤ u
  · have hclosed : IsClosed {v | v ∈ Ici (0:ℝ) ∧ Z v ω = 0} :=
      hc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
    have hsub : Ici (0:ℝ) ∩ range Rat.cast ⊆ {v | v ∈ Ici (0:ℝ) ∧ Z v ω = 0} := by
      rintro v ⟨hv, q, rfl⟩
      exact ⟨hv, hr q hv⟩
    have hntr : (Ici (0:ℝ)).Nontrivial := by
      refine ⟨0, by simp, 1, by simp, by norm_num⟩
    have hdense := closure_ordConnected_inter_rat (s := Ici (0:ℝ)) ordConnected_Ici hntr
    rw [isClosed_Ici.closure_eq] at hdense
    exact sub_eq_zero.mp (hclosed.closure_subset_iff.mpr hsub (hdense.symm ▸ hu0)).2
  · exact hp u ⟨hu, le_of_not_ge hu0⟩

/-- Any two continuous adapted solutions of the delay Itô equation driven
by the same Brownian motion and with the same history are indistinguishable. -/
theorem solvesItoDelay_pathwise_unique (F : Filtration ℝ≥0 mΩ) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (bm : ∀ t, Measurable[F t] (B t))
    (bi : ∀ t : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω (u : ℝ≥0) => B (t+u) ω - B t ω) inferInstance) (F t) P)
    {a b σ : ℝ} {h : ℝ≥0} (hh : 0 < h) {X Y : ℝ → Ω → ℝ}
    (xm : ∀ t : ℝ≥0, Measurable[F t] (X t)) (ym : ∀ t : ℝ≥0, Measurable[F t] (Y t))
    (xmeas : ∀ t : ℝ, Measurable (X t)) (ymeas : ∀ t : ℝ, Measurable (Y t))
    (xc : ∀ᵐ ω ∂P, ContinuousOn (fun u => X u ω) (Ici (-(h:ℝ))))
    (yc : ∀ᵐ ω ∂P, ContinuousOn (fun u => Y u ω) (Ici (-(h:ℝ))))
    (xsol : SolvesItoDelay P B a b σ h X) (ysol : SolvesItoDelay P B a b σ h Y)
    (hist : ∀ᵐ ω ∂P, ∀ u ∈ Icc (-(h:ℝ)) 0, X u ω = Y u ω) :
    ∀ᵐ ω ∂P, ∀ u ∈ Ici (-(h:ℝ)), X u ω = Y u ω := by
  let : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  exact solvesSumDelay_pathwise_unique F hB bm bi hh xm ym xc yc
    (xsol.to_sum xmeas xc) (ysol.to_sum ymeas yc) hist

end PHYS20911.BrownianIto

end

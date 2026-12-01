import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod

section

/-! Weighted L² continuity of applying a deterministic operator kernel to a
fixed integrand. This lets a kernel-valued Bochner integral pass through the
multiplier and then through a continuous stochastic integral. -/

open Filter MeasureTheory
open scoped ENNReal

namespace PHYS20911.Section2.WeightedKernel

noncomputable section

variable {S T E : Type*} [MeasurableSpace S] [MeasurableSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The measure on kernel arguments obtained by pushing forward the energy of the integrand. -/
def kernelMeasure (μ : Measure S) (τ : S → T) (H : S → E) : Measure T :=
  (μ.withDensity (fun q => ENNReal.ofReal (‖H q‖ ^ 2))).map τ

variable {μ : Measure S} {τ : S → T} {H : S → E}

omit [NormedSpace ℝ E] in
/-- A square-integrable integrand gives a finite measure on the kernel arguments. -/
theorem kernelMeasure_isFinite (hτ : Measurable τ) (hH : MemLp H 2 μ) :
    IsFiniteMeasure (kernelMeasure μ τ H) := by
  constructor
  rw [kernelMeasure, Measure.map_apply hτ MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm] using
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by simp) hH.eLpNorm_lt_top

omit [NormedSpace ℝ E] in
private theorem weight_aemeasurable (hH : AEStronglyMeasurable H μ) :
    AEMeasurable (fun q => ENNReal.ofReal (‖H q‖ ^ 2)) μ :=
  (hH.norm.aemeasurable.pow_const 2).ennreal_ofReal

/-- A kernel equality for the energy measure survives evaluation against the integrand. -/
theorem eval_congr (hτ : Measurable τ) (hH : AEStronglyMeasurable H μ)
    {K L : T → E →L[ℝ] E} (h : K =ᵐ[kernelMeasure μ τ H] L) :
    (fun q => K (τ q) (H q)) =ᵐ[μ] fun q => L (τ q) (H q) := by
  have hτ' : AEMeasurable τ (μ.withDensity (fun q => ENNReal.ofReal (‖H q‖ ^ 2))) :=
    hτ.aemeasurable
  have hcomp : ∀ᵐ q ∂μ.withDensity (fun q => ENNReal.ofReal (‖H q‖ ^ 2)),
      K (τ q) = L (τ q) := (Measure.tendsto_ae_map hτ') h
  filter_upwards [(ae_withDensity_iff' (weight_aemeasurable hH)).mp hcomp] with q hq
  by_cases hz : H q = 0
  · simp [hz]
  · rw [hq (by simpa [ENNReal.ofReal_eq_zero, sq_nonpos_iff] using hz)]

private theorem eval_aestronglyMeasurable (hτ : Measurable τ) (hH : AEStronglyMeasurable H μ)
    {K : T → E →L[ℝ] E} (hK : AEStronglyMeasurable K (kernelMeasure μ τ H)) :
    AEStronglyMeasurable (fun q => K (τ q) (H q)) μ := by
  let K' := hK.mk K
  have hcont : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hK' : StronglyMeasurable (K' ∘ τ) := hK.stronglyMeasurable_mk.comp_measurable hτ
  exact (hcont.comp_aestronglyMeasurable (hK'.aestronglyMeasurable.prodMk hH)).congr
    (eval_congr hτ hH hK.ae_eq_mk.symm)

/-- The (L^2) seminorm bound comes from the operator norm and the definition of the weight. -/
theorem eLpNorm_eval_le (hτ : Measurable τ) (hH : AEStronglyMeasurable H μ)
    {K : T → E →L[ℝ] E} (hK : AEStronglyMeasurable K (kernelMeasure μ τ H)) :
    eLpNorm (fun q => K (τ q) (H q)) 2 μ ≤ eLpNorm K 2 (kernelMeasure μ τ H) := by
  let ρ := fun q => ENNReal.ofReal (‖H q‖ ^ 2)
  let g := fun t => ‖K t‖ₑ ^ (2 : ℕ)
  have hg : AEMeasurable g (kernelMeasure μ τ H) := hK.eNorm.pow_const 2
  have hτ' : AEMeasurable τ (μ.withDensity ρ) := hτ.aemeasurable
  have hgτ : AEMeasurable (fun q => g (τ q)) (μ.withDensity ρ) :=
    hg.comp_aemeasurable' hτ'
  have hi : (∫⁻ q, ‖K (τ q) (H q)‖ₑ ^ (2 : ℕ) ∂μ) ≤
      ∫⁻ t, g t ∂kernelMeasure μ τ H := by
    rw [show (∫⁻ t, g t ∂kernelMeasure μ τ H) = ∫⁻ q, g (τ q) ∂μ.withDensity ρ
      from lintegral_map' hg hτ', lintegral_withDensity_eq_lintegral_mul₀'
      (weight_aemeasurable hH) hgτ]
    apply lintegral_mono
    intro q
    have hb : ‖K (τ q) (H q)‖ₑ ≤ ‖H q‖ₑ * ‖K (τ q)‖ₑ := calc
      _ = ENNReal.ofReal ‖K (τ q) (H q)‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (‖K (τ q)‖ * ‖H q‖) :=
        ENNReal.ofReal_le_ofReal ((K (τ q)).le_opNorm (H q))
      _ = _ := by rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, mul_comm]
    change ‖K (τ q) (H q)‖ₑ ^ (2 : ℕ) ≤ ρ q * ‖K (τ q)‖ₑ ^ (2 : ℕ)
    rw [show ρ q = ‖H q‖ₑ ^ (2 : ℕ) by
      simp [ρ, ENNReal.ofReal_pow (norm_nonneg _)], ← mul_pow]
    exact pow_le_pow_left' hb 2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
    (eval_aestronglyMeasurable hτ hH hK),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hK]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  exact ENNReal.rpow_le_rpow hi (by norm_num)

/-- Evaluation against the fixed integrand maps weighted (L^2) functions into (L^2(mu)). -/
theorem memLp_eval (hτ : Measurable τ) (hH : AEStronglyMeasurable H μ)
    {K : T → E →L[ℝ] E} (hK : MemLp K 2 (kernelMeasure μ τ H)) :
    MemLp (fun q => K (τ q) (H q)) 2 μ := by
  exact lt_of_le_of_lt (eLpNorm_eval_le hτ hH hK.aestronglyMeasurable) hK.eLpNorm_lt_top

private def kernelEval (hτ : Measurable τ) (hH : AEStronglyMeasurable H μ)
    (K : Lp (E →L[ℝ] E) 2 (kernelMeasure μ τ H)) : Lp E 2 μ :=
  (memLp_eval hτ hH (Lp.memLp K)).toLp (fun q => K (τ q) (H q))

private theorem kernelEval_coe (hτ : Measurable τ) (hH : AEStronglyMeasurable H μ)
    (K : Lp (E →L[ℝ] E) 2 (kernelMeasure μ τ H)) :
    kernelEval hτ hH K =ᵐ[μ] fun q => K (τ q) (H q) :=
  (memLp_eval hτ hH (Lp.memLp K)).coeFn_toLp

private def kernelMulLinear (hτ : Measurable τ) (hH : AEStronglyMeasurable H μ) :
    Lp (E →L[ℝ] E) 2 (kernelMeasure μ τ H) →ₗ[ℝ] Lp E 2 μ where
  toFun := kernelEval hτ hH
  map_add' K L := by
    apply Lp.ext
    refine (kernelEval_coe hτ hH (K + L)).trans ((eval_congr hτ hH (Lp.coeFn_add K L)).trans ?_)
    filter_upwards [kernelEval_coe hτ hH K, kernelEval_coe hτ hH L,
      Lp.coeFn_add (kernelEval hτ hH K) (kernelEval hτ hH L)] with q hK hL hsum
    simp only [Pi.add_apply, add_apply, hsum, hK, hL]
  map_smul' a K := by
    apply Lp.ext
    refine (kernelEval_coe hτ hH (a • K)).trans ((eval_congr hτ hH (Lp.coeFn_smul a K)).trans ?_)
    filter_upwards [kernelEval_coe hτ hH K,
      Lp.coeFn_smul a (kernelEval hτ hH K)] with q hK hmul
    simp only [Pi.smul_apply, RingHom.id_apply, smul_apply, hmul, hK]

private theorem kernelMulLinear_norm_le (hτ : Measurable τ) (hH : AEStronglyMeasurable H μ)
    (K : Lp (E →L[ℝ] E) 2 (kernelMeasure μ τ H)) :
    ‖kernelMulLinear hτ hH K‖ ≤ 1 * ‖K‖ := by
  simp only [one_mul]
  change ‖kernelEval hτ hH K‖ ≤ ‖K‖
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (kernelEval_coe hτ hH K)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top K)
    (eLpNorm_eval_le hτ hH (Lp.aestronglyMeasurable K))

/-- The deterministic kernel multiplier for a fixed stochastic integrand. -/
def kernelMul (hτ : Measurable τ) (hH : AEStronglyMeasurable H μ) :
    Lp (E →L[ℝ] E) 2 (kernelMeasure μ τ H) →L[ℝ] Lp E 2 μ :=
  (kernelMulLinear hτ hH).mkContinuous 1 (kernelMulLinear_norm_le hτ hH)

/-- The multiplier is a contraction. -/
theorem kernelMul_norm_le (hτ : Measurable τ) (hH : AEStronglyMeasurable H μ) :
    ‖kernelMul hτ hH‖ ≤ 1 :=
  (kernelMulLinear hτ hH).mkContinuous_norm_le zero_le_one (kernelMulLinear_norm_le hτ hH)

/-- The output is represented by applying the kernel to the integrand pointwise. -/
theorem kernelMul_coe (hτ : Measurable τ) (hH : AEStronglyMeasurable H μ)
    (K : Lp (E →L[ℝ] E) 2 (kernelMeasure μ τ H)) :
    kernelMul hτ hH K =ᵐ[μ] fun q => K (τ q) (H q) := kernelEval_coe hτ hH K

/-- The same representation holds for any chosen function in the kernel's (L^2) class. -/
theorem kernelMul_toLp_coe (hτ : Measurable τ) (hH : AEStronglyMeasurable H μ)
    {K : T → E →L[ℝ] E} (hK : MemLp K 2 (kernelMeasure μ τ H)) :
    kernelMul hτ hH (hK.toLp K) =ᵐ[μ] fun q => K (τ q) (H q) :=
  (kernelMul_coe hτ hH _).trans (eval_congr hτ hH hK.coeFn_toLp)

/-- Composing a kernel on the left commutes with applying it to the integrand. -/
theorem kernelMul_commutes (hτ : Measurable τ) (hH : AEStronglyMeasurable H μ)
    (A : E →L[ℝ] E) (K : Lp (E →L[ℝ] E) 2 (kernelMeasure μ τ H)) :
    kernelMul hτ hH ((ContinuousLinearMap.compL ℝ E E E A).compLpL 2
      (kernelMeasure μ τ H) K) = A.compLpL 2 μ (kernelMul hτ hH K) := by
  let B := ContinuousLinearMap.compL ℝ E E E A
  apply Lp.ext
  refine (kernelMul_coe hτ hH _).trans ((eval_congr hτ hH (B.coeFn_compLpL K)).trans ?_)
  filter_upwards [A.coeFn_compLpL (kernelMul hτ hH K), kernelMul_coe hτ hH K] with q hA hK
  simp only [B, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, hA, hK]

end

end PHYS20911.Section2.WeightedKernel

end

section

/-! A common time-energy measure for the Brownian and jump kernel multipliers. -/

open MeasureTheory Set
open scoped ENNReal

namespace PHYS20911.Section2.WeightedKernel

noncomputable section

variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ ν : Measure S}

private def restrictL2Fun (h : μ ≤ ν) (f : Lp E 2 ν) : Lp E 2 μ :=
  ((Lp.memLp f).mono_measure h).toLp f

private theorem restrictL2Fun_coe (h : μ ≤ ν) (f : Lp E 2 ν) :
    restrictL2Fun h f =ᵐ[μ] f := ((Lp.memLp f).mono_measure h).coeFn_toLp

private def restrictL2Linear (h : μ ≤ ν) : Lp E 2 ν →ₗ[ℝ] Lp E 2 μ where
  toFun := restrictL2Fun h
  map_add' f g := by
    apply Lp.ext
    filter_upwards [restrictL2Fun_coe h (f+g), restrictL2Fun_coe h f, restrictL2Fun_coe h g,
      ae_mono h (Lp.coeFn_add f g), Lp.coeFn_add (restrictL2Fun h f) (restrictL2Fun h g)]
      with s hfg hf hg hsum hs
    simp only [hfg, hs, hsum, Pi.add_apply, hf, hg]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [restrictL2Fun_coe h (c • f), restrictL2Fun_coe h f,
      ae_mono h (Lp.coeFn_smul c f), Lp.coeFn_smul c (restrictL2Fun h f)] with s hcf hf hcf' hs
    simp only [hcf, hs, hcf', Pi.smul_apply, hf, RingHom.id_apply]

private theorem restrictL2Linear_bound (h : μ ≤ ν) (f : Lp E 2 ν) :
    ‖restrictL2Linear h f‖ ≤ 1 * ‖f‖ := by
  change ‖restrictL2Fun h f‖ ≤ _
  rw [Lp.norm_def, Lp.norm_def, one_mul, eLpNorm_congr_ae (restrictL2Fun_coe h f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure f h)

/-- View an L² class in any smaller measure. The representative and
operator norm are controlled by the original class. -/
def restrictL2 (h : μ ≤ ν) : Lp E 2 ν →L[ℝ] Lp E 2 μ :=
  (restrictL2Linear h).mkContinuous 1 (restrictL2Linear_bound h)

theorem restrictL2_coe (h : μ ≤ ν) (f : Lp E 2 ν) :
    restrictL2 h f =ᵐ[μ] f := restrictL2Fun_coe h f

omit [NormedSpace ℝ E] in
theorem kernelMeasure_nullTime {τ : S → ℝ} {H : S → E}
    (hτ : Measurable τ) (hNull : ∀ t : ℝ, μ (τ ⁻¹' {t}) = 0) :
    NullSingletonClass (kernelMeasure μ τ H) := by
  constructor
  intro t
  rw [kernelMeasure, Measure.map_apply hτ (measurableSet_singleton t)]
  exact withDensity_absolutelyContinuous μ _ (hNull t)

omit [NormedSpace ℝ E] in
/-- If the time coordinate is a product coordinate of an atomless measure,
the weighted time measure is atomless as required for the causal cutoff. -/
theorem kernelMeasure_prod_nullTime (ρ : Measure ℝ) [NullSingletonClass ρ]
    (μ : Measure S) [SFinite μ] (H : ℝ × S → E) :
    NullSingletonClass (kernelMeasure (ρ.prod μ) Prod.fst H) := by
  apply kernelMeasure_nullTime measurable_fst
  intro t
  have he : Prod.fst ⁻¹' ({t} : Set ℝ) = ({t} : Set ℝ) ×ˢ (univ : Set S) := by
    ext q
    simp
  rw [he, Measure.prod_prod, measure_singleton, zero_mul]

/-- Use the same time-energy measure for both types of noise by taking any
measure dominating each of the two pushed-forward coefficient energies. -/
def kernelMulOfLe {T : Type*} [MeasurableSpace T] {τ : S → T} {H : S → E}
    (hτ : Measurable τ) (hH : AEStronglyMeasurable H μ)
    {η : Measure T} (hη : kernelMeasure μ τ H ≤ η) :
    Lp (E →L[ℝ] E) 2 η →L[ℝ] Lp E 2 μ :=
  (kernelMul hτ hH).comp (restrictL2 hη)

theorem kernelMulOfLe_coe {T : Type*} [MeasurableSpace T] {τ : S → T} {H : S → E}
    (hτ : Measurable τ) (hH : AEStronglyMeasurable H μ)
    {η : Measure T} (hη : kernelMeasure μ τ H ≤ η) (K : Lp (E →L[ℝ] E) 2 η) :
    kernelMulOfLe hτ hH hη K =ᵐ[μ] fun q => K (τ q) (H q) :=
  (kernelMul_coe hτ hH (restrictL2 hη K)).trans
    (eval_congr hτ hH (restrictL2_coe hη K))

/-- On the terminal time window a causal resolvent row gives exactly the
propagated Brownian or jump coefficient. This proves the representative
identification used in the terminal second-moment identity. -/
theorem kernelMulOfLe_terminal_coe (ρ : Measure ℝ) (μ : Measure S) [SFinite μ]
    {t : ℝ} {H : ℝ × S → E} (hH : AEStronglyMeasurable H ((ρ.restrict (Ioc 0 t)).prod μ))
    {η : Measure ℝ} (hη : kernelMeasure ((ρ.restrict (Ioc 0 t)).prod μ) Prod.fst H ≤ η)
    {R : ℝ → E →L[ℝ] E} (K : Lp (E →L[ℝ] E) 2 η)
    (hK : ∀ᵐ s ∂η, K s = if 0 ≤ s ∧ s ≤ t then R (t-s) else 0) :
    kernelMulOfLe measurable_fst hH hη K =ᵐ[(ρ.restrict (Ioc 0 t)).prod μ]
      fun q => R (t-q.1) (H q) := by
  have htime : ∀ᵐ q ∂(ρ.restrict (Ioc 0 t)).prod μ, q.1 ∈ Ioc 0 t := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).2
    filter_upwards [ae_restrict_mem (μ := ρ) (measurableSet_Ioc (a := 0) (b := t))] with s hs
    exact ae_of_all _ fun _ => hs
  have hhK := eval_congr measurable_fst hH (ae_mono hη hK)
  filter_upwards [kernelMulOfLe_coe measurable_fst hH hη K, hhK, htime] with q hrep hk ht
  rw [hrep, hk, if_pos ⟨ht.1.le,ht.2⟩]

end

end PHYS20911.Section2.WeightedKernel

end

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Order.Cadlag

section

/-! Completing elementary stochastic integration maps in their exact energy
norms and transferring orthogonality and energy to the resulting integrals. -/

open MeasureTheory
open scoped InnerProductSpace

namespace PHYS20911.Section2

section Extension

variable {H W J SW SJ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SJ] [Module ℝ SJ]

/-- Complete a simple stochastic integral map in its integrand energy norm.
The map on the dense elementary integrands is a linear map whose norm
identity is available before continuity or completion. -/
noncomputable def completeIntegral {S D : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (e : S →ₗ[ℝ] D) (I : S →ₗ[ℝ] H) (hd : DenseRange e)
    (he : ∀ s, ‖I s‖ = ‖e s‖) : D →ₗᵢ[ℝ] H :=
  I.extendOfIsometry hd he

@[simp] theorem completeIntegral_on_simple {S D : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (e : S →ₗ[ℝ] D) (I : S →ₗ[ℝ] H) (hd : DenseRange e)
    (he : ∀ s, ‖I s‖ = ‖e s‖) (x : S) :
    completeIntegral e I hd he (e x) = I x := by
  exact LinearMap.extendOfIsometry_eq (f := I) (e := e) hd he x

/-- The default predictable domain is the closure of the elementary
integrands in their ambient L² space. Density is automatic on this domain. -/
noncomputable def simpleIntoClosure {S D : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup D] [NormedSpace ℝ D] (e : S →ₗ[ℝ] D) :
    S →ₗ[ℝ] e.range.topologicalClosure :=
  e.codRestrict _ (fun x => e.range.le_topologicalClosure (LinearMap.mem_range_self e x))

theorem simpleIntoClosure_dense {S D : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup D] [NormedSpace ℝ D] (e : S →ₗ[ℝ] D) :
    DenseRange (simpleIntoClosure e) := by
  intro v
  have hr : Subtype.val '' Set.range (simpleIntoClosure e) = Set.range e := by
    rw [← Set.range_comp]
    rfl
  rw [closure_subtype, hr]
  exact v.property

/-- In the canonical closed domain the linear isometric integral is built
from the elementary map and the elementary energy identity. -/
noncomputable def integralOnSimpleClosure {S D : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (e : S →ₗ[ℝ] D) (I : S →ₗ[ℝ] H) (he : ∀ s, ‖I s‖ = ‖e s‖) :
    e.range.topologicalClosure →ₗᵢ[ℝ] H :=
  completeIntegral (simpleIntoClosure e) I (simpleIntoClosure_dense e) he

/-- A fixed continuous linear transformation on state values commutes with
completed stochastic integration if it commutes on elementary integrands.
On a finite grid the latter identity is scalar linearity of each summand. -/
theorem completeIntegral_commutes {S D : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (e : S →ₗ[ℝ] D) (I : S →ₗ[ℝ] H) (hd : DenseRange e)
    (he : ∀ s, ‖I s‖ = ‖e s‖)
    (A : H →L[ℝ] H) (liftA : D →L[ℝ] D) (simpleA : S →ₗ[ℝ] S)
    (hlift : ∀ u, liftA (e u) = e (simpleA u))
    (hcomm : ∀ u, I (simpleA u) = A (I u)) (x : D) :
    completeIntegral e I hd he (liftA x) = A (completeIntegral e I hd he x) := by
  have hclosed : IsClosed {u | completeIntegral e I hd he (liftA u) =
      A (completeIntegral e I hd he u)} :=
    isClosed_eq ((completeIntegral e I hd he).continuous.comp liftA.continuous)
      (A.continuous.comp (completeIntegral e I hd he).continuous)
  refine hd.induction ?_ hclosed x
  rintro _ ⟨u, rfl⟩
  change completeIntegral e I hd he (liftA (e u)) = A (completeIntegral e I hd he (e u))
  rw [hlift, completeIntegral_on_simple, completeIntegral_on_simple, hcomm]

/-- Orthogonality to the initial state passes to all completed integrands. -/
theorem completeIntegral_orthogonal {S D : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (e : S →ₗ[ℝ] D) (I : S →ₗ[ℝ] H) (hd : DenseRange e)
    (he : ∀ s, ‖I s‖ = ‖e s‖) (z : H)
    (horth : ∀ x, ⟪z, I x⟫_ℝ = 0) (v : D) :
    ⟪z, completeIntegral e I hd he v⟫_ℝ = 0 := by
  refine hd.induction ?_ (isClosed_eq ?_ continuous_const) v
  · rintro _ ⟨x, rfl⟩
    simpa only [completeIntegral_on_simple] using horth x
  · exact continuous_const.inner (completeIntegral e I hd he).continuous

/-- Orthogonality of the Brownian and compensated jump integrals on elementary
integrands implies orthogonality on the completed predictable spaces. -/
theorem completeIntegrals_orthogonal
    (ew : SW →ₗ[ℝ] W) (ej : SJ →ₗ[ℝ] J)
    (Iw : SW →ₗ[ℝ] H) (Ij : SJ →ₗ[ℝ] H)
    (dw : DenseRange ew) (dj : DenseRange ej)
    (hw : ∀ s, ‖Iw s‖ = ‖ew s‖) (hj : ∀ s, ‖Ij s‖ = ‖ej s‖)
    (orth : ∀ x y, ⟪Iw x, Ij y⟫_ℝ = 0) (v : W) (w : J) :
    ⟪completeIntegral ew Iw dw hw v, completeIntegral ej Ij dj hj w⟫_ℝ = 0 := by
  refine dw.induction ?_ (isClosed_eq ?_ continuous_const) v
  · rintro _ ⟨x, rfl⟩
    simpa only [completeIntegral_on_simple] using
      completeIntegral_orthogonal ej Ij dj hj (Iw x) (orth x) w
  · exact (completeIntegral ew Iw dw hw).continuous.inner continuous_const

/-- Mixed energy in the Hilbert space of random states. This proves cancellation
of all three cross terms after constructing the two completed integrals. -/
theorem completeIntegrals_energy
    (ew : SW →ₗ[ℝ] W) (ej : SJ →ₗ[ℝ] J)
    (Iw : SW →ₗ[ℝ] H) (Ij : SJ →ₗ[ℝ] H)
    (dw : DenseRange ew) (dj : DenseRange ej)
    (hw : ∀ s, ‖Iw s‖ = ‖ew s‖) (hj : ∀ s, ‖Ij s‖ = ‖ej s‖)
    (orth : ∀ x y, ⟪Iw x, Ij y⟫_ℝ = 0) {z : H}
    (zw : ∀ x, ⟪z, Iw x⟫_ℝ = 0) (zj : ∀ y, ⟪z, Ij y⟫_ℝ = 0)
    (v : W) (w : J) :
    ‖z + completeIntegral ew Iw dw hw v + completeIntegral ej Ij dj hj w‖^2 =
      ‖z‖^2 + ‖v‖^2 + ‖w‖^2 := by
  have hwj := completeIntegrals_orthogonal ew ej Iw Ij dw dj hw hj orth v w
  have hzw := completeIntegral_orthogonal ew Iw dw hw z zw v
  have hzj := completeIntegral_orthogonal ej Ij dj hj z zj w
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, hwj, hzw, hzj]
  simp

end Extension

section ExpectedEnergy

variable {Ω U V E SW SJ : Type*}
  [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SJ] [Module ℝ SJ]

omit [CompleteSpace E] in
theorem expected_sq_as_L2_norm (P : Measure Ω) (z : Lp E 2 P) :
    (∫ ω, ‖z ω‖^2 ∂P) = ‖z‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) z z).symm

/-- If the actual solution has been represented in variation-of-constants
form, its second moment is the deterministic-history energy plus the two
integrand energies. The predictable spaces may be proper closed subspaces
of their ambient L² spaces. -/
theorem expected_energy_of_mixed_convolutions (P : Measure Ω) (ηw : Measure U) (ηj : Measure V)
    (Prw : Submodule ℝ (Lp E 2 ηw)) (Prj : Submodule ℝ (Lp E 2 ηj))
    (ew : SW →ₗ[ℝ] Prw) (ej : SJ →ₗ[ℝ] Prj)
    (Iw : SW →ₗ[ℝ] Lp E 2 P) (Ij : SJ →ₗ[ℝ] Lp E 2 P)
    (dw : DenseRange ew) (dj : DenseRange ej)
    (hw : ∀ s, ‖Iw s‖ = ‖ew s‖) (hj : ∀ s, ‖Ij s‖ = ‖ej s‖)
    (orth : ∀ x y, ⟪Iw x, Ij y⟫_ℝ = 0) {x z : Lp E 2 P}
    (zw : ∀ v, ⟪z, Iw v⟫_ℝ = 0) (zj : ∀ w, ⟪z, Ij w⟫_ℝ = 0)
    (v : Prw) (w : Prj)
    (hrep : x = z + completeIntegral ew Iw dw hw v + completeIntegral ej Ij dj hj w) :
    (∫ ω, ‖x ω‖^2 ∂P) = (∫ ω, ‖z ω‖^2 ∂P) +
      (∫ u, ‖(v : Lp E 2 ηw) u‖^2 ∂ηw) + (∫ u, ‖(w : Lp E 2 ηj) u‖^2 ∂ηj) := by
  rw [expected_sq_as_L2_norm, expected_sq_as_L2_norm, expected_sq_as_L2_norm,
    expected_sq_as_L2_norm, hrep]
  exact completeIntegrals_energy ew ej Iw Ij dw dj hw hj orth zw zj v w

end ExpectedEnergy

end PHYS20911.Section2

end

section

/-! Identification of the two product-space L² energies with the
compensator/time energy in the second-moment equation. -/

open MeasureTheory Set
open scoped InnerProductSpace

namespace PHYS20911.Section2

noncomputable def BrownianEnergyMeasure {Ω J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace J] (P : Measure Ω) (T : ℝ) :
    Measure (ℝ × Ω × J) := (volume.restrict (Ioc 0 T)).prod (P.prod Measure.count)

noncomputable def JumpEnergyMeasure {Ω U : Type*}
    [MeasurableSpace Ω] [MeasurableSpace U] (P : Measure Ω) (ν : Measure U) (T : ℝ) :
    Measure (ℝ × Ω × U) := (volume.restrict (Ioc 0 T)).prod (P.prod ν)

theorem mixed_product_energy_eq {Ω J U : Type*}
    [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSpace U]
    [Fintype J] [MeasurableSingletonClass J]
    (P : Measure Ω) [SFinite P] (ν : Measure U) [SFinite ν]
    {T : ℝ} (hT : 0 ≤ T) (f : ℝ × Ω × J → ℝ) (g : ℝ × Ω × U → ℝ)
    (hf : Integrable f (BrownianEnergyMeasure P T))
    (hg : Integrable g (JumpEnergyMeasure P ν T)) :
    (∫ q, f q ∂BrownianEnergyMeasure P T) +
      (∫ q, g q ∂JumpEnergyMeasure P ν T) =
    ∫ s in 0..T, ∫ ω, ((∑ j, f (s, ω, j)) + ∫ u, g (s, ω, u) ∂ν) ∂P := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let ff (s : ℝ) := ∫ q : Ω × J, f (s,q) ∂P.prod Measure.count
  let gg (s : ℝ) := ∫ q : Ω × U, g (s,q) ∂P.prod ν
  have hf' : Integrable f (μ.prod (P.prod Measure.count)) := hf
  have hg' : Integrable g (μ.prod (P.prod ν)) := hg
  calc
    _ = (∫ s, ff s ∂μ) + (∫ s, gg s ∂μ) := by
      exact congrArg₂ (· + ·) (integral_prod f hf') (integral_prod g hg')
    _ = ∫ s, ff s + gg s ∂μ :=
      (integral_add hf'.integral_prod_left hg'.integral_prod_left).symm
    _ = ∫ s, (∫ ω, ((∑ j, f (s, ω, j)) + ∫ u, g (s, ω, u) ∂ν) ∂P) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf'.prod_right_ae, hg'.prod_right_ae] with s hfs hgs
      unfold ff gg
      rw [integral_prod _ hfs, integral_prod _ hgs]
      simp only [integral_count]
      simpa only [integral_count] using
        (integral_add hfs.integral_prod_left hgs.integral_prod_left).symm
    _ = _ := (intervalIntegral.integral_of_le hT).symm

section ExpectedEnergy

variable {Ω U J E SW SJ : Type*}
  [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace J]
  [Fintype J] [MeasurableSingletonClass J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SJ] [Module ℝ SJ]

/-- The energies in the stochastic isometry are the ordinary integrals of
the propagated coefficients against time, probability and the compensator. -/
theorem expected_energy_of_propagated_convolutions (P : Measure Ω) [SFinite P]
    (ν : Measure U) [SFinite ν] {T : ℝ} (hT : 0 ≤ T)
    (R : ℝ → E →L[ℝ] E) (C : ℝ → J → E →L[ℝ] E)
    (G : ℝ → U → E →L[ℝ] E) (X : ℝ → Ω → E)
    (Prw : Submodule ℝ (Lp E 2 (BrownianEnergyMeasure (J := J) P T)))
    (Prj : Submodule ℝ (Lp E 2 (JumpEnergyMeasure P ν T)))
    (ew : SW →ₗ[ℝ] Prw) (ej : SJ →ₗ[ℝ] Prj)
    (Iw : SW →ₗ[ℝ] Lp E 2 P) (Ij : SJ →ₗ[ℝ] Lp E 2 P)
    (dw : DenseRange ew) (dj : DenseRange ej)
    (hw : ∀ s, ‖Iw s‖ = ‖ew s‖) (hj : ∀ s, ‖Ij s‖ = ‖ej s‖)
    (orth : ∀ x y, ⟪Iw x, Ij y⟫_ℝ = 0) {x z : Lp E 2 P}
    (zw : ∀ v, ⟪z, Iw v⟫_ℝ = 0) (zj : ∀ w, ⟪z, Ij w⟫_ℝ = 0)
    (v : Prw) (w : Prj)
    (hv : (v : Lp E 2 (BrownianEnergyMeasure (J := J) P T)) =ᵐ[BrownianEnergyMeasure P T]
      fun q => R (T-q.1) (C q.1 q.2.2 (X q.1 q.2.1)))
    (hw' : (w : Lp E 2 (JumpEnergyMeasure P ν T)) =ᵐ[JumpEnergyMeasure P ν T]
      fun q => R (T-q.1) (G q.1 q.2.2 (X q.1 q.2.1)))
    (hrep : x = z + completeIntegral ew Iw dw hw v + completeIntegral ej Ij dj hj w) :
    (∫ ω, ‖x ω‖^2 ∂P) = (∫ ω, ‖z ω‖^2 ∂P) +
      ∫ s in 0..T, ∫ ω, ((∑ j, ‖R (T-s) (C s j (X s ω))‖^2) +
        ∫ u, ‖R (T-s) (G s u (X s ω))‖^2 ∂ν) ∂P := by
  let f (q : ℝ × Ω × J) := ‖R (T-q.1) (C q.1 q.2.2 (X q.1 q.2.1))‖^2
  let g (q : ℝ × Ω × U) := ‖R (T-q.1) (G q.1 q.2.2 (X q.1 q.2.1))‖^2
  have hvp : (fun q => ‖(v : Lp E 2 (BrownianEnergyMeasure (J := J) P T)) q‖^2)
      =ᵐ[BrownianEnergyMeasure P T] f :=
    hv.mono (fun _ h => congrArg (fun y : E => ‖y‖^2) h)
  have hwp : (fun q => ‖(w : Lp E 2 (JumpEnergyMeasure P ν T)) q‖^2)
      =ᵐ[JumpEnergyMeasure P ν T] g :=
    hw'.mono (fun _ h => congrArg (fun y : E => ‖y‖^2) h)
  have hf : Integrable f (BrownianEnergyMeasure P T) :=
    ((Lp.memLp (v : Lp E 2 (BrownianEnergyMeasure (J := J) P T))).integrable_norm_pow
      (p := 2) (by decide)).congr hvp
  have hg : Integrable g (JumpEnergyMeasure P ν T) :=
    ((Lp.memLp (w : Lp E 2 (JumpEnergyMeasure P ν T))).integrable_norm_pow
      (p := 2) (by decide)).congr hwp
  rw [expected_energy_of_mixed_convolutions P _ _ Prw Prj ew ej Iw Ij dw dj hw hj orth
    zw zj v w hrep, integral_congr_ae hvp, integral_congr_ae hwp, add_assoc,
    mixed_product_energy_eq P ν hT f g hf hg]

end ExpectedEnergy

end PHYS20911.Section2

end

section

/-! Stochastic variation of constants on a fixed time horizon, in mean square.
The stochastic integral is a continuous linear map on a space of integrands.
Separate lemmas connect the pointwise causal resolvent to Bochner integration. -/

open MeasureTheory Set intervalIntegral
open scoped ENNReal

namespace PHYS20911.Section2.StochasticResolvent

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {J : Type*} [Fintype J]

/-- Fixed-delay drift with finitely many delayed terms. -/
def drift (A : E →L[ℝ] E) (B : J → E →L[ℝ] E) (h : J → ℝ)
    (X : ℝ → E) (t : ℝ) : E :=
  A (X t) + ∑ j, B j (X (t - h j))

/-- The state-space resolvent equation, in its integral formulation. -/
def IsResolvent (A : E →L[ℝ] E) (B : J → E →L[ℝ] E) (h : J → ℝ)
    (R : ℝ → E →L[ℝ] E) : Prop :=
  (∀ t < 0, R t = 0) ∧
  (∀ a b, IntervalIntegrable
    (fun u ↦ A.comp (R u) + ∑ j, (B j).comp (R (u - h j))) volume a b) ∧
  (∀ t ≥ 0, R t = ContinuousLinearMap.id ℝ E +
    ∫ u in (0 : ℝ)..t, A.comp (R u) + ∑ j, (B j).comp (R (u - h j)))

/-- The kernel includes both endpoints for the pointwise identity.
For time measures without atoms the endpoint convention does not affect its L² class. -/
def causal {F : Type*} [Zero F] (R : ℝ → F) (t s : ℝ) : F :=
  if 0 ≤ s ∧ s ≤ t then R (t - s) else 0

omit [CompleteSpace E] in
/-- Resolvent identity after truncation to the past, for every `t ≥ 0` and every `s`. -/
theorem causal_eq {A : E →L[ℝ] E} {B : J → E →L[ℝ] E} {h : J → ℝ}
    {R : ℝ → E →L[ℝ] E} (hR : IsResolvent A B h R)
    (hh : ∀ j, 0 ≤ h j) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    causal R t s = causal (fun _ ↦ ContinuousLinearMap.id ℝ E) t s +
      ∫ u in (0 : ℝ)..t, A.comp (causal R u s) +
        ∑ j, (B j).comp (causal R (u - h j) s) := by
  let D (u : ℝ) := A.comp (R u) + ∑ j, (B j).comp (R (u - h j))
  let C (u : ℝ) := A.comp (causal R u s) + ∑ j, (B j).comp (causal R (u - h j) s)
  change causal R t s = causal (fun _ ↦ ContinuousLinearMap.id ℝ E) t s +
    ∫ u in (0 : ℝ)..t, C u
  by_cases hs : 0 ≤ s
  · have zero_before (u : ℝ) (hu : u < s) : C u = 0 := by
      have hdr (j : J) : ¬ s ≤ u - h j := by linarith [hh j]
      simp [C, causal, hu.not_ge, hdr]
    by_cases hst : s ≤ t
    · have hleft : (∫ u in (0 : ℝ)..s, C u) = 0 := by
        rw [intervalIntegral.integral_congr_Ioo_of_le hs (g := fun _ ↦ 0)
          (fun u hu ↦ zero_before u hu.2), intervalIntegral.integral_zero]
      have hli : IntervalIntegrable C volume 0 s := by
        have hzero : IntervalIntegrable (fun _ : ℝ ↦ (0 : E →L[ℝ] E)) volume 0 s :=
          intervalIntegrable_const
        exact hzero.congr_uIoo (by
          rw [uIoo_of_le hs]
          exact fun u hu ↦ (zero_before u hu.2).symm)
      have heq (u : ℝ) (hu : s ≤ u) : C u = D (u - s) := by
        have hdel (j : J) : causal R (u - h j) s = R (u - s - h j) := by
          by_cases hj : s ≤ u - h j
          · simp [causal, hs, hj, sub_right_comm u]
          · simp [causal, hs, hj, hR.1 _ (by linarith : u - s - h j < 0)]
        have hcur : causal R u s = R (u - s) := by simp [causal, hs, hu]
        simp only [C, D, hcur, hdel]
      have hshift : IntervalIntegrable (fun u ↦ D (u - s)) volume s t := by
        simpa [sub_add_cancel] using (hR.2.1 0 (t - s)).comp_sub_right s
      have hri : IntervalIntegrable C volume s t := by
        refine hshift.congr ?_
        rw [uIoc_of_le hst]
        exact fun u hu ↦ (heq u hu.1.le).symm
      have hright : (∫ u in s..t, C u) = ∫ u in (0 : ℝ)..(t - s), D u := by
        rw [intervalIntegral.integral_congr (fun u hu ↦ heq u ((show u ∈ Icc s t by simpa [uIcc_of_le hst] using hu).1)),
          intervalIntegral.integral_comp_sub_right, sub_self]
      rw [← intervalIntegral.integral_add_adjacent_intervals hli hri, hleft, zero_add, hright]
      simpa only [causal, hs, hst, and_self, ite_true] using hR.2.2 (t - s) (sub_nonneg.mpr hst)
    · have hzero : (∫ u in (0 : ℝ)..t, C u) = 0 := by
        rw [intervalIntegral.integral_of_le ht]
        calc
          _ = ∫ _u in Ioc 0 t, (0 : E →L[ℝ] E) :=
            setIntegral_congr_fun measurableSet_Ioc (fun u hu ↦ zero_before u (lt_of_le_of_lt hu.2 (lt_of_not_ge hst)))
          _ = 0 := integral_zero _ _
      simp [causal, hs, hst, hzero]
  · simp [causal, hs, C]


/-- For a fixed additive forcing, the equation is an equality at every time in
the Banach space of random states. The history is supplied separately. -/
def Solves (A : E →L[ℝ] E) (B : J → E →L[ℝ] E) (h : J → ℝ)
    (T : ℝ) (F X : ℝ → E) : Prop :=
  ∀ t ∈ Icc 0 T, IntervalIntegrable (drift A B h X) volume 0 t ∧
    X t = F t + ∫ u in (0 : ℝ)..t, drift A B h X u

omit [CompleteSpace E] in
theorem drift_sub (A : E →L[ℝ] E) (B : J → E →L[ℝ] E) (h : J → ℝ)
    (X Y : ℝ → E) (u : ℝ) :
    drift A B h (X - Y) u = drift A B h X u - drift A B h Y u := by
  simp only [drift, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]
  abel

omit [CompleteSpace E] in
/-- A short forward interval on which the norm of the drift has Lipschitz
constant `c` preserves zero history if its length is strictly smaller than `1/c`. -/
private theorem zero_on_short_interval {A : E →L[ℝ] E} {B : J → E →L[ℝ] E}
    {h : J → ℝ} (hh : ∀ j, 0 ≤ h j) {Y : ℝ → E}
    {a b : ℝ} (hY : Solves A B h b 0 Y) (ha : 0 ≤ a) (hab : a ≤ b)
    (hsmall : (‖A‖ + ∑ j, ‖B j‖) * (b - a) < 1)
    (hpast : ∀ t ≤ a, Y t = 0) :
    ∀ t ≤ b, Y t = 0 := by
  let c := ‖A‖ + ∑ j, ‖B j‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hb : 0 ≤ b := ha.trans hab
  have hcont : ContinuousOn Y (Icc 0 b) := by
    have hprimitive := intervalIntegral.continuousOn_primitive_interval'
      (hY b ⟨hb, le_rfl⟩).1 left_mem_uIcc
    rw [uIcc_of_le hb] at hprimitive
    refine hprimitive.congr ?_
    intro u hu
    simpa using (hY u hu).2
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hab) (hcont.norm.mono (Icc_subset_Icc_left ha))
  have hbound (v : ℝ) (hv : v ≤ b) : ‖Y v‖ ≤ ‖Y m‖ := by
    by_cases h : v ≤ a
    · simp [hpast v h]
    · exact hmax ⟨le_of_not_ge h, hv⟩
  have hD (u : ℝ) (hu : u ≤ b) : ‖drift A B h Y u‖ ≤ c * ‖Y m‖ := by
    calc
      ‖drift A B h Y u‖ ≤ ‖A (Y u)‖ + ∑ j, ‖B j (Y (u - h j))‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ ‖A‖ * ‖Y m‖ + ∑ j, ‖B j‖ * ‖Y m‖ := by
        refine add_le_add ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hbound u hu)
          (norm_nonneg A))) (Finset.sum_le_sum (fun j _ ↦ ?_))
        exact ((B j).le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (hbound _ (by linarith [hh j])) (norm_nonneg (B j)))
      _ = c * ‖Y m‖ := by rw [← Finset.sum_mul, ← add_mul]
  have hE (u : ℝ) (hu : u ∈ Icc 0 b) : Y u = ∫ v in (0 : ℝ)..u, drift A B h Y v := by
    simpa using (hY u hu).2
  have hIa : (∫ u in (0 : ℝ)..a, drift A B h Y u) = 0 :=
    (hE a ⟨ha, hab⟩).symm.trans (hpast a le_rfl)
  have hm0 : m ∈ Icc 0 b := ⟨ha.trans hm.1, hm.2⟩
  have hI0a := (hY a ⟨ha, hab⟩).1
  have hIam := hI0a.symm.trans (hY m hm0).1
  have hmEq : Y m = ∫ u in a..m, drift A B h Y u := by
    rw [hE m hm0, ← intervalIntegral.integral_add_adjacent_intervals hI0a hIam, hIa, zero_add]
  have hmLe : ‖Y m‖ ≤ (c * (b - a)) * ‖Y m‖ := by
    conv_lhs => rw [hmEq]
    -- Keep the norm of the maximizer on the right so that the estimate can be closed.
    calc
      _ ≤ (c * ‖Y m‖) * |m - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const
          (fun u hu ↦ hD u (by rw [uIoc_of_le hm.1] at hu; exact hu.2.trans hm.2))
      _ ≤ (c * (b - a)) * ‖Y m‖ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hm.1), mul_right_comm c]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sub_le_sub_right hm.2 a) hc) (norm_nonneg _)
  have hmZero : ‖Y m‖ = 0 := by
    by_contra hn
    have hmPos := lt_of_le_of_ne (norm_nonneg (Y m)) (Ne.symm hn)
    have hlt : (c * (b - a)) * ‖Y m‖ < 1 * ‖Y m‖ :=
      mul_lt_mul_of_pos_right hsmall hmPos
    linarith
  intro t ht
  exact norm_le_zero_iff.mp ((hbound t ht).trans (le_of_eq hmZero))

omit [CompleteSpace E] in
/-- The homogeneous equation with zero history has only the zero solution
on the prescribed time horizon. -/
theorem eq_zero_of_solves_zero {A : E →L[ℝ] E} {B : J → E →L[ℝ] E} {h : J → ℝ}
    (hh : ∀ j, 0 ≤ h j) {Y : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hY : Solves A B h T 0 Y) (hYpast : ∀ t ≤ 0, Y t = 0) :
    EqOn Y 0 (Icc 0 T) := by
  let c := ‖A‖ + ∑ j, ‖B j‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let d := 1 / (c + 1)
  have hd : 0 < d := one_div_pos.mpr (by linarith)
  have hcd : c * d < 1 := by
    dsimp [d]
    rw [mul_one_div, div_lt_iff₀ (by linarith)]
    linarith
  let b (n : ℕ) := min ((n : ℝ) * d) T
  have hstep (n : ℕ) : ∀ t ≤ b n, Y t = 0 := by
    induction n with
    | zero =>
      simpa [b, min_eq_left hT] using hYpast
    | succ n ih =>
      have hleft : 0 ≤ b n := le_min (by positivity) hT
      have hlen : b (n + 1) ≤ b n + d := by
        dsimp only [b]
        by_cases hn : (n : ℝ) * d ≤ T
        · rw [min_eq_left hn]
          apply (min_le_left _ _).trans
          push_cast
          linarith
        · rw [min_eq_right (le_of_not_ge hn)]
          exact (min_le_right _ _).trans (by linarith)
      have hmono : b n ≤ b (n + 1) := by
        apply min_le_min (mul_le_mul_of_nonneg_right _ hd.le) le_rfl
        exact_mod_cast Nat.le_succ n
      refine zero_on_short_interval (A := A) (B := B) hh (a := b n) (b := b (n + 1))
        ?_ hleft hmono ?_ ih
      · intro t ht
        exact hY t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
      · have hbnd : b (n + 1) - b n ≤ d := by linarith
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbnd hc) hcd
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / d)
  exact hstep n t (le_min ((div_lt_iff₀ hd).mp hn).le ht.2)

omit [CompleteSpace E] in
/-- Subtract solutions with the same drift, retaining the difference of the forcings. -/
theorem Solves.sub {A : E →L[ℝ] E} {B : J → E →L[ℝ] E} {h : J → ℝ}
    {F G X Y : ℝ → E} {T : ℝ} (hX : Solves A B h T F X) (hY : Solves A B h T G Y) :
    Solves A B h T (F - G) (X - Y) := by
  intro t ht
  have hdrift : drift A B h (X - Y) = fun u ↦ drift A B h X u - drift A B h Y u :=
    funext (drift_sub A B h X Y)
  rw [hdrift]
  refine ⟨(hX t ht).1.sub (hY t ht).1, ?_⟩
  rw [intervalIntegral.integral_sub (hX t ht).1 (hY t ht).1]
  simp only [Pi.sub_apply]
  rw [(hX t ht).2, (hY t ht).2]
  abel

omit [CompleteSpace E] in
/-- Solutions with identical forcing and identical history agree at every time
on the prescribed horizon. -/
theorem solves_unique {A : E →L[ℝ] E} {B : J → E →L[ℝ] E} {h : J → ℝ}
    (hh : ∀ j, 0 ≤ h j) {F X Y : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hX : Solves A B h T F X) (hY : Solves A B h T F Y)
    (hpast : ∀ t ≤ 0, X t = Y t) : EqOn X Y (Icc 0 T) := by
  have hXY : Solves A B h T 0 (X - Y) := by simpa using hX.sub hY
  have hz := eq_zero_of_solves_zero hh hT hXY fun t ht ↦ by
    simp [hpast t ht]
  intro t ht
  exact sub_eq_zero.mp (hz ht)

section L2Sections

variable {U S : Type*} [MeasurableSpace U] [MeasurableSpace S]
variable {μ : Measure U} {ν : Measure S} [SFinite μ] [IsFiniteMeasure ν]

/-- Test an L² class against the indicator of a measurable set. The test is a
bounded linear map by the L²–L² Hölder pairing. -/
private def lpSetIntegral (s : Set S) (hs : MeasurableSet s) : Lp E 2 ν →L[ℝ] E :=
  (ContinuousLinearMap.lsmul (E := E) ℝ ℝ).lpPairing ν 2 2
    (indicatorConstLp 2 hs (measure_ne_top ν s) (1 : ℝ))

private theorem lpSetIntegral_apply (s : Set S) (hs : MeasurableSet s) (f : Lp E 2 ν) :
    lpSetIntegral (ν := ν) s hs f = ∫ x in s, f x ∂ν := by
  rw [lpSetIntegral, ContinuousLinearMap.lpPairing_eq_integral, ← MeasureTheory.integral_indicator hs]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [show (indicatorConstLp 2 hs (measure_ne_top ν s) (1 : ℝ) : Lp ℝ 2 ν)
      =ᵐ[ν] s.indicator (fun _ ↦ (1 : ℝ)) from indicatorConstLp_coeFn] with x hx
  rw [hx]
  by_cases hx : x ∈ s <;> simp [hx]

/-- Bochner integration of an L²-valued curve agrees with integration of its
sections whenever the sections have a jointly integrable representative.
No point evaluation map on L² classes is used. -/
theorem integral_lp_eq_of_sections (F : U → Lp E 2 ν) (f : U → S → E) (g : Lp E 2 ν)
    (hF : Integrable F μ) (hf : Integrable (Function.uncurry f) (μ.prod ν))
    (hrep : ∀ᵐ u ∂μ, ∀ᵐ s ∂ν, F u s = f u s)
    (hg : ∀ᵐ s ∂ν, g s = ∫ u, f u s ∂μ) :
    (∫ u, F u ∂μ) = g := by
  apply Lp.ext
  apply Lp.ae_eq_of_forall_setIntegral_eq _ _ two_ne_zero ENNReal.coe_ne_top
  · intro s _ _
    exact (memLp_one_iff_integrable.mp ((Lp.memLp _).mono_exponent (by norm_num))).integrableOn
  · intro s _ _
    exact (memLp_one_iff_integrable.mp ((Lp.memLp _).mono_exponent (by norm_num))).integrableOn
  · intro s hs _
    calc
      (∫ x in s, (∫ u, F u ∂μ) x ∂ν)
          = ∫ u, (∫ x in s, F u x ∂ν) ∂μ := by
            simp_rw [← lpSetIntegral_apply s hs, (lpSetIntegral s hs).integral_comp_comm hF]
      _ = ∫ u, (∫ x in s, f u x ∂ν) ∂μ := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards [hrep] with u hu
            exact MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_le_self) hu)
      _ = ∫ x in s, (∫ u, f u x ∂μ) ∂ν := by
            exact integral_integral_swap (hf.mono_measure
              (Measure.prod_mono (le_refl μ) Measure.restrict_le_self))
      _ = ∫ x in s, g x ∂ν :=
            (MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_le_self) hg)).symm

end L2Sections

section CoefficientL2

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

/-- Postcomposition by a deterministic operator on the L² space of kernels. -/
def postcomposeL2 (A : E →L[ℝ] E) : Lp (E →L[ℝ] E) 2 ν →L[ℝ] Lp (E →L[ℝ] E) 2 ν :=
  (ContinuousLinearMap.compL ℝ E E E A).compLpL 2 ν

omit [CompleteSpace E] [IsFiniteMeasure ν] in
theorem postcomposeL2_ae (A : E →L[ℝ] E) (K : Lp (E →L[ℝ] E) 2 ν) :
    ∀ᵐ s ∂ν, postcomposeL2 A K s = A.comp (K s) :=
  (ContinuousLinearMap.compL ℝ E E E A).coeFn_compLp K

/-- The drift integrand before taking the stochastic integral, at coordinate `s`. -/
def kernelDrift (A : E →L[ℝ] E) (B : J → E →L[ℝ] E) (h : J → ℝ)
    (R : ℝ → E →L[ℝ] E) (u s : ℝ) : E →L[ℝ] E :=
  A.comp (causal R u s) + ∑ j, (B j).comp (causal R (u - h j) s)

omit [CompleteSpace E] in
theorem causal_stronglyMeasurable {R : ℝ → E →L[ℝ] E} (hR : StronglyMeasurable R) :
    StronglyMeasurable (Function.uncurry (causal R)) := by
  apply StronglyMeasurable.ite
  · exact (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  · exact hR.comp_measurable (measurable_fst.sub measurable_snd)
  · exact stronglyMeasurable_const

omit [CompleteSpace E] in
theorem kernelDrift_stronglyMeasurable {R : ℝ → E →L[ℝ] E} (hR : StronglyMeasurable R)
    (A : E →L[ℝ] E) (B : J → E →L[ℝ] E) (h : J → ℝ) :
    StronglyMeasurable (Function.uncurry (kernelDrift A B h R)) := by
  have hc := causal_stronglyMeasurable hR
  change StronglyMeasurable (fun x : ℝ × ℝ ↦ A.comp (causal R x.1 x.2) +
    ∑ j, (B j).comp (causal R (x.1 - h j) x.2))
  refine ((ContinuousLinearMap.compL ℝ E E E A).continuous.comp_stronglyMeasurable hc).add ?_
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
  exact ((ContinuousLinearMap.compL ℝ E E E (B j)).continuous.comp_stronglyMeasurable
    (hc.comp_measurable ((measurable_fst.sub measurable_const).prodMk measurable_snd)))

omit [CompleteSpace E] in
theorem kernelDrift_integrable_of_bounded {R : ℝ → E →L[ℝ] E}
    (hRm : StronglyMeasurable R) {M : ℝ} (hM : 0 ≤ M) (hR : ∀ t, ‖R t‖ ≤ M)
    (A : E →L[ℝ] E) (B : J → E →L[ℝ] E) (h : J → ℝ) (t : ℝ) :
    Integrable (Function.uncurry (kernelDrift A B h R))
      ((volume.restrict (Ioc 0 t)).prod ν) := by
  have hc (v w : ℝ) : ‖causal R v w‖ ≤ M := by
    unfold causal
    split_ifs
    · exact hR _
    · simpa using hM
  apply memLp_one_iff_integrable.mp
  refine MemLp.of_bound (kernelDrift_stronglyMeasurable hRm A B h).aestronglyMeasurable
    ((‖A‖ + ∑ j, ‖B j‖) * M) (Filter.Eventually.of_forall fun x ↦ ?_)
  change ‖A.comp (causal R x.1 x.2) + ∑ j, (B j).comp (causal R (x.1 - h j) x.2)‖ ≤ _
  calc
    _ ≤ ‖A.comp (causal R x.1 x.2)‖ + ∑ j, ‖(B j).comp (causal R (x.1 - h j) x.2)‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ ‖A‖ * M + ∑ j, ‖B j‖ * M := by
      refine add_le_add ((A.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hc _ _)
        (norm_nonneg A))) (Finset.sum_le_sum (fun j _ ↦ ?_))
      exact ((B j).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hc _ _) (norm_nonneg _))
    _ = _ := by rw [← Finset.sum_mul, ← add_mul]

omit [CompleteSpace E] [IsFiniteMeasure ν] in
theorem l2_drift_intervalIntegrable_of_continuous
    (A : E →L[ℝ] E) (B : J → E →L[ℝ] E) (h : J → ℝ)
    {K : ℝ → Lp (E →L[ℝ] E) 2 ν} (hK : Continuous K) (t : ℝ) :
    IntervalIntegrable (drift (postcomposeL2 A) (fun j ↦ postcomposeL2 (B j)) h K) volume 0 t := by
  apply Continuous.intervalIntegrable
  unfold drift
  refine ((postcomposeL2 A).continuous.comp hK).add (continuous_finsetSum _ fun j _ ↦ ?_)
  exact (postcomposeL2 (B j)).continuous.comp (hK.comp (continuous_id.sub continuous_const))

omit [CompleteSpace E] [IsFiniteMeasure ν] in
theorem l2_drift_ae {A : E →L[ℝ] E} {B : J → E →L[ℝ] E} {h : J → ℝ}
    {R : ℝ → E →L[ℝ] E} {K : ℝ → Lp (E →L[ℝ] E) 2 ν}
    (hK : ∀ t, ∀ᵐ s ∂ν, K t s = causal R t s) (u : ℝ) :
    ∀ᵐ s ∂ν, drift (postcomposeL2 A) (fun j ↦ postcomposeL2 (B j)) h K u s =
      kernelDrift A B h R u s := by
  let c := postcomposeL2 A (K u)
  let d (j : J) := postcomposeL2 (B j) (K (u - h j))
  change ∀ᵐ s ∂ν, (c + ∑ j, d j) s = kernelDrift A B h R u s
  have hd : ∀ᵐ s ∂ν, ∀ j, d j s = (B j).comp (causal R (u - h j) s) :=
    Filter.eventually_all.mpr fun j ↦ by
      filter_upwards [postcomposeL2_ae (B j) (K (u - h j)), hK (u - h j)] with s h₁ h₂
      exact h₁.trans (congrArg (B j).comp h₂)
  filter_upwards [Lp.coeFn_add c (∑ j, d j), Lp.coeFn_fun_finsetSum Finset.univ d,
    postcomposeL2_ae A (K u), hK u, hd] with s hsum hdsum hc hk hd
  calc
    _ = c s + ∑ j, d j s := by rw [hsum, Pi.add_apply, hdsum]
    _ = _ := by
      unfold kernelDrift
      rw [show c s = A.comp (K u s) from hc, hk]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ hd j

/-- The class of causal kernels satisfies the integrated delay law in a genuine
weighted time L². The hypotheses are integrability and representative properties. -/
theorem solves_l2_of_causal {A : E →L[ℝ] E} {B : J → E →L[ℝ] E} {h : J → ℝ}
    {R : ℝ → E →L[ℝ] E} (hR : IsResolvent A B h R) (hh : ∀ j, 0 ≤ h j)
    {Q K : ℝ → Lp (E →L[ℝ] E) 2 ν} {T : ℝ}
    (hQ : ∀ t, ∀ᵐ s ∂ν, Q t s = causal (fun _ ↦ ContinuousLinearMap.id ℝ E) t s)
    (hK : ∀ t, ∀ᵐ s ∂ν, K t s = causal R t s)
    (hInt : ∀ t ∈ Icc 0 T, IntervalIntegrable
      (drift (postcomposeL2 A) (fun j ↦ postcomposeL2 (B j)) h K) volume 0 t)
    (hJoint : ∀ t ∈ Icc 0 T, Integrable (Function.uncurry (kernelDrift A B h R))
      ((volume.restrict (Ioc 0 t)).prod ν)) :
    Solves (postcomposeL2 A) (fun j ↦ postcomposeL2 (B j)) h T Q K := by
  intro t ht
  refine ⟨hInt t ht, ?_⟩
  have heq : (∫ u in (0 : ℝ)..t,
      drift (postcomposeL2 A) (fun j ↦ postcomposeL2 (B j)) h K u) = K t - Q t := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine integral_lp_eq_of_sections _ (kernelDrift A B h R) _ (hInt t ht).1
      (hJoint t ht) (Filter.Eventually.of_forall (l2_drift_ae hK)) ?_
    filter_upwards [Lp.coeFn_sub (K t) (Q t), hK t, hQ t] with s hsub hks hqs
    rw [hsub, Pi.sub_apply, hks, hqs, sub_eq_iff_eq_add, add_comm]
    simpa only [kernelDrift, intervalIntegral.integral_of_le ht.1] using causal_eq hR hh ht.1 s
  rw [heq]
  abel

omit [CompleteSpace E] [IsFiniteMeasure ν] in
/-- Under an atomless time measure the causal section at a nonpositive observation
time represents zero, including the endpoint `t = 0`. -/
theorem causal_l2_zero_before [NullSingletonClass ν] {R : ℝ → E →L[ℝ] E}
    {K : ℝ → Lp (E →L[ℝ] E) 2 ν} (hK : ∀ t, ∀ᵐ s ∂ν, K t s = causal R t s)
    {t : ℝ} (ht : t ≤ 0) : K t = 0 := by
  apply Lp.ext
  filter_upwards [hK t, ν.ae_ne 0, Lp.coeFn_zero (E →L[ℝ] E) 2 ν] with s hs hne hz
  have hnot : ¬ (0 ≤ s ∧ s ≤ t) := fun h ↦ hne (le_antisymm (h.2.trans ht) h.1)
  rw [hs, hz]
  exact ite_eq_right hnot

end CoefficientL2

section Integrator

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Fubini for the stochastic integral, with the multiplication identities
needed for a finite sum of drift terms. The Bochner integral is over drift time. -/
theorem solves_of_integrand_eq
    (I : V →L[ℝ] E) (A : E →L[ℝ] E) (B : J → E →L[ℝ] E) (h : J → ℝ)
    (Ain : V →L[ℝ] V) (Bin : J → V →L[ℝ] V) (Q K : ℝ → V)
    (hA : ∀ v, I (Ain v) = A (I v)) (hB : ∀ j v, I (Bin j v) = B j (I v))
    {T : ℝ} (hK : Solves Ain Bin h T Q K) :
    Solves A B h T (I ∘ Q) (I ∘ K) := by
  intro t ht
  have hcomm (u : ℝ) : I (drift Ain Bin h K u) = drift A B h (I ∘ K) u := by
    simp [drift, hA, hB]
  refine ⟨?_, ?_⟩
  · have hi := (hK t ht).1
    change Integrable (drift A B h (I ∘ K)) (volume.restrict (Ioc 0 t)) ∧
      Integrable (drift A B h (I ∘ K)) (volume.restrict (Ioc t 0))
    simpa only [hcomm] using And.intro (I.integrable_comp hi.1) (I.integrable_comp hi.2)
  · change I (K t) = I (Q t) + ∫ u in (0 : ℝ)..t, drift A B h (I ∘ K) u
    calc
      I (K t) = I (Q t) + I (∫ u in (0 : ℝ)..t, drift Ain Bin h K u) := by
        rw [(hK t ht).2, I.map_add]
      _ = I (Q t) + ∫ u in (0 : ℝ)..t, drift A B h (I ∘ K) u := by
        rw [← I.intervalIntegral_comp_comm (hK t ht).1]
        simp only [hcomm]

/-- The (L^2)-valued stochastic convolution is forced by the delay equation
with zero history, provided the integrand-level Bochner equality has been proved. -/
theorem eq_convolution_of_solves
    (I : V →L[ℝ] E) (A : E →L[ℝ] E) (B : J → E →L[ℝ] E) (h : J → ℝ)
    (Ain : V →L[ℝ] V) (Bin : J → V →L[ℝ] V) (Q K : ℝ → V) (X : ℝ → E)
    (hh : ∀ j, 0 ≤ h j) (hA : ∀ v, I (Ain v) = A (I v))
    (hB : ∀ j v, I (Bin j v) = B j (I v))
    {T : ℝ} (hT : 0 ≤ T) (hK : Solves Ain Bin h T Q K) (hKpast : ∀ t ≤ 0, K t = 0)
    (hX : Solves A B h T (I ∘ Q) X) (hXpast : ∀ t ≤ 0, X t = 0) :
    EqOn X (I ∘ K) (Icc 0 T) :=
  solves_unique hh hT hX (solves_of_integrand_eq I A B h Ain Bin Q K hA hB hK)
    (fun t ht ↦ by simp [hXpast t ht, hKpast t ht])

/-- Subtract the deterministic response with the same history, then identify the
zero-history correction with the convolution. The starting assumption on `X`
is its original equation with additive forcing. -/
theorem eq_response_add_convolution
    (I : V →L[ℝ] E) (A : E →L[ℝ] E) (B : J → E →L[ℝ] E) (h : J → ℝ)
    (Ain : V →L[ℝ] V) (Bin : J → V →L[ℝ] V) (Q K : ℝ → V) (X Z F : ℝ → E)
    (hh : ∀ j, 0 ≤ h j) (hA : ∀ v, I (Ain v) = A (I v))
    (hB : ∀ j v, I (Bin j v) = B j (I v))
    {T : ℝ} (hT : 0 ≤ T) (hK : Solves Ain Bin h T Q K) (hKpast : ∀ t ≤ 0, K t = 0)
    (hX : Solves A B h T (F + I ∘ Q) X) (hZ : Solves A B h T F Z)
    (hPast : ∀ t ≤ 0, X t = Z t) :
    EqOn X (Z + I ∘ K) (Icc 0 T) := by
  have hY : Solves A B h T (I ∘ Q) (X - Z) := by
    simpa [add_comm F] using hX.sub hZ
  have hYpast (t : ℝ) (ht : t ≤ 0) : (X - Z) t = 0 := by simp [hPast t ht]
  have hEq := eq_convolution_of_solves I A B h Ain Bin Q K (X - Z)
    hh hA hB hT hK hKpast hY hYpast
  intro t ht
  simpa only [Pi.add_apply, Function.comp_apply, add_comm (Z t)] using sub_eq_iff_eq_add.mp (hEq ht)

end Integrator

/-- The causal variation-of-constants formula on one finite horizon. The input
integrator includes multiplication by the fixed predictable noise coefficient.
Its stated equivariance is the fact that deterministic state operators can be
taken through that stochastic integral. -/
theorem eq_response_add_causal
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    {ν : Measure ℝ} [IsFiniteMeasure ν] [NullSingletonClass ν]
    (I : Lp (E →L[ℝ] E) 2 ν →L[ℝ] S)
    (A : E →L[ℝ] E) (B : J → E →L[ℝ] E) (h : J → ℝ)
    (Aout : S →L[ℝ] S) (Bout : J → S →L[ℝ] S) (X Z F : ℝ → S)
    {R : ℝ → E →L[ℝ] E} (hR : IsResolvent A B h R) (hh : ∀ j, 0 ≤ h j)
    (hA : ∀ v, I (postcomposeL2 A v) = Aout (I v))
    (hB : ∀ j v, I (postcomposeL2 (B j) v) = Bout j (I v))
    {Q K : ℝ → Lp (E →L[ℝ] E) 2 ν} {T : ℝ} (hT : 0 ≤ T)
    (hQ : ∀ t, ∀ᵐ s ∂ν, Q t s = causal (fun _ ↦ ContinuousLinearMap.id ℝ E) t s)
    (hK : ∀ t, ∀ᵐ s ∂ν, K t s = causal R t s)
    (hInt : ∀ t ∈ Icc 0 T, IntervalIntegrable
      (drift (postcomposeL2 A) (fun j ↦ postcomposeL2 (B j)) h K) volume 0 t)
    (hJoint : ∀ t ∈ Icc 0 T, Integrable (Function.uncurry (kernelDrift A B h R))
      ((volume.restrict (Ioc 0 t)).prod ν))
    (hX : Solves Aout Bout h T (F + I ∘ Q) X) (hZ : Solves Aout Bout h T F Z)
    (hPast : ∀ t ≤ 0, X t = Z t) :
    EqOn X (Z + I ∘ K) (Icc 0 T) :=
  eq_response_add_convolution I Aout Bout h (postcomposeL2 A) (fun j ↦ postcomposeL2 (B j))
    Q K X Z F hh hA hB hT (solves_l2_of_causal hR hh hQ hK hInt hJoint)
    (fun _ ht ↦ causal_l2_zero_before hK ht) hX hZ hPast

end
end PHYS20911.Section2.StochasticResolvent

end

section

/-! A càdlàg process and its left limit have the same second moments
for Lebesgue-almost every time. -/

open Filter MeasureTheory Set
open scoped Topology

namespace PHYS20911.Section2

/-- A bound for the path on an open interval also bounds its left limit there. -/
private theorem dist_leftLim_le_of_Ioo {E : Type*} [MetricSpace E] {f : ℝ → E}
    (hf : IsCadlag f) {a b y r : ℝ} {c : E}
    (hy : y ∈ Ioo a b) (h : ∀ z ∈ Ioo a b, dist (f z) c ≤ r) :
    dist (f.leftLim y) c ≤ r := by
  apply Metric.mem_closedBall.mp
  apply Metric.isClosed_closedBall.mem_of_tendsto (hf.tendsto_nhdsLT_leftLim y)
  filter_upwards [Ioo_mem_nhdsLT hy.1] with z hz
  exact Metric.mem_closedBall.mpr (h z ⟨hz.1, hz.2.trans hy.2⟩)

/-- Jumps of a real-time càdlàg path of size at least a fixed positive
threshold form a discrete set. -/
theorem cadlag_large_jumps_isDiscrete {E : Type*} [MetricSpace E] {f : ℝ → E}
    (hf : IsCadlag f) {ε : ℝ} (hε : 0 < ε) :
    IsDiscrete {t | ε ≤ dist (f.leftLim t) (f t)} := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  have hrad : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨a, ha, hl⟩ := (nhdsLT_basis x).mem_iff.mp
    ((hf.tendsto_nhdsLT_leftLim x).eventually (Metric.ball_mem_nhds (f.leftLim x) hrad))
  obtain ⟨b, hb, hr⟩ := (nhdsGT_basis x).mem_iff.mp
    ((hf.isRightContinuous x).tendsto.eventually (Metric.ball_mem_nhds (f x) hrad))
  have jump_lt {l u y : ℝ} {c : E} (hy : y ∈ Ioo l u)
      (h : ∀ z ∈ Ioo l u, f z ∈ Metric.ball c (ε / 3)) :
      dist (f.leftLim y) (f y) < ε := by
    have hleft := dist_leftLim_le_of_Ioo hf hy
      (fun z hz => (Metric.mem_ball.mp (h z hz)).le)
    have hright := Metric.mem_ball.mp (h y hy)
    have htriangle := dist_triangle (f.leftLim y) c (f y)
    rw [dist_comm c (f y)] at htriangle
    linarith
  refine ⟨Ioo a b, isOpen_Ioo, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hjump⟩
    change ε ≤ dist (f.leftLim y) (f y) at hjump
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · exact (not_lt_of_ge hjump (jump_lt ⟨hy.1, hlt⟩ (fun _ hz => hl hz))).elim
    · rfl
    · exact (not_lt_of_ge hjump (jump_lt ⟨hgt, hy.2⟩ (fun _ hz => hr hz))).elim
  · intro hy
    rw [mem_singleton_iff.mp hy]
    exact ⟨⟨ha, hb⟩, hx⟩

/-- A real-time càdlàg path can differ from its left limit only countably often. -/
theorem cadlag_leftLim_ne_countable {E : Type*} [MetricSpace E] {f : ℝ → E}
    (hf : IsCadlag f) : {t | f.leftLim t ≠ f t}.Countable := by
  let S (n : ℕ) : Set ℝ := {t | 1 / (n + 1 : ℝ) ≤ dist (f.leftLim t) (f t)}
  have hS (n : ℕ) : (S n).Countable := by
    apply (HereditarilyLindelofSpace.isLindelof (S n)).countable_of_isDiscrete
    exact cadlag_large_jumps_isDiscrete hf (by positivity)
  apply (Set.countable_iUnion hS).mono
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr ht)
  exact mem_iUnion.mpr ⟨n, hn.le⟩

section Process

variable {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]
variable (P : Measure Ω) [SFinite P] (X : ℝ → Ω → E)

/-- The order left limit of individual sample paths. -/
noncomputable def cadlagLeft (t : ℝ) (ω : Ω) : E := (fun s => X s ω).leftLim t

/-- Fubini transfers the pathwise result to product measure and to time sections.
Measurability of the equality set is the only joint measurability used here. -/
theorem cadlag_leftLim_ae (hcad : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hEq : MeasurableSet {q : ℝ × Ω | cadlagLeft X q.1 q.2 = X q.1 q.2}) :
    (∀ᵐ q ∂volume.prod P, cadlagLeft X q.1 q.2 = X q.1 q.2) ∧
      (∀ᵐ t ∂volume, ∀ᵐ ω ∂P, cadlagLeft X t ω = X t ω) := by
  have hpath : ∀ᵐ ω ∂P, ∀ᵐ t ∂volume, cadlagLeft X t ω = X t ω := by
    filter_upwards [hcad] with ω hω
    simpa only [cadlagLeft, mem_ofPred_eq, not_not] using
      (cadlag_leftLim_ne_countable hω).ae_notMem (volume : Measure ℝ)
  have hsections := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := P) hEq).mpr hpath
  exact ⟨(Measure.ae_prod_iff_ae_ae hEq).mpr hsections, hsections⟩

/-- Joint measurability of the two processes ensures the Fubini hypothesis. -/
theorem cadlag_leftLim_ae_of_joint_measurable [MeasurableSpace E] [MeasurableEq E]
    (hcad : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hX : Measurable (fun q : ℝ × Ω => X q.1 q.2))
    (hLeft : Measurable (fun q : ℝ × Ω => cadlagLeft X q.1 q.2)) :
    (∀ᵐ q ∂volume.prod P, cadlagLeft X q.1 q.2 = X q.1 q.2) ∧
      (∀ᵐ t ∂volume, ∀ᵐ ω ∂P, cadlagLeft X t ω = X t ω) :=
  cadlag_leftLim_ae P X hcad (measurableSet_eq_fun hLeft hX)

end Process

/-- The Bochner second moments of the two processes agree for a.e. time.
At times with finite second moments, these are the usual second moments. -/
theorem cadlag_leftLim_secondMoment_ae {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (P : Measure Ω) [SFinite P] (X : ℝ → Ω → E)
    (hcad : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hEq : MeasurableSet {q : ℝ × Ω | cadlagLeft X q.1 q.2 = X q.1 q.2}) :
    ∀ᵐ t ∂volume, (∫ ω, ‖cadlagLeft X t ω‖ ^ 2 ∂P) = ∫ ω, ‖X t ω‖ ^ 2 ∂P := by
  filter_upwards [(cadlag_leftLim_ae P X hcad hEq).2] with t ht
  exact integral_congr_ae (ht.mono (fun _ h => congrArg (fun z : E => ‖z‖ ^ 2) h))

/-- The extended nonnegative second moments also agree, including infinite values. -/
theorem cadlag_leftLim_extendedSecondMoment_ae {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (P : Measure Ω) [SFinite P] (X : ℝ → Ω → E)
    (hcad : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hEq : MeasurableSet {q : ℝ × Ω | cadlagLeft X q.1 q.2 = X q.1 q.2}) :
    ∀ᵐ t ∂volume, (∫⁻ ω, ENNReal.ofReal (‖cadlagLeft X t ω‖ ^ 2) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (‖X t ω‖ ^ 2) ∂P := by
  filter_upwards [(cadlag_leftLim_ae P X hcad hEq).2] with t ht
  exact lintegral_congr_ae (ht.mono (fun _ h => congrArg (fun z : E => ENNReal.ofReal (‖z‖ ^ 2)) h))

end PHYS20911.Section2

end

section

/-! The mixed-noise second-moment identity obtained from the delay equation
with its stochastic forcing. This combines the preceding causal resolvent,
completion, orthogonality and product-measure calculations. -/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace PHYS20911.Section2

open StochasticResolvent

section

variable {Ω U J D E SW SJ : Type*}
  [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace J]
  [Fintype J] [MeasurableSingletonClass J] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SJ] [Module ℝ SJ]

/-- Variation of constants and the mixed Brownian–Poisson second-moment
identity for an L² solution. The two coefficient maps place the fixed
predictable noise coefficient in the corresponding completed integrand
spaces. At the final time their representatives are the propagated left-state
coefficients. The moment identity and the variation formula are conclusions. -/
theorem mixed_delay_second_moment
    (P : Measure Ω) [SFinite P] (ν : Measure U) [SFinite ν]
    {T : ℝ} (hT : 0 ≤ T) {τ : Measure ℝ} [IsFiniteMeasure τ] [NullSingletonClass τ]
    (A : E →L[ℝ] E) (B : D → E →L[ℝ] E) (h : D → ℝ)
    {R : ℝ → E →L[ℝ] E} (hR : IsResolvent A B h R) (hh : ∀ j, 0 ≤ h j)
    (C : ℝ → J → E →L[ℝ] E) (G : ℝ → U → E →L[ℝ] E) (path : ℝ → Ω → E)
    (Prw : Submodule ℝ (Lp E 2 (BrownianEnergyMeasure (J := J) P T)))
    (Prj : Submodule ℝ (Lp E 2 (JumpEnergyMeasure P ν T)))
    (ew : SW →ₗ[ℝ] Prw) (ej : SJ →ₗ[ℝ] Prj)
    (Iw : SW →ₗ[ℝ] Lp E 2 P) (Ij : SJ →ₗ[ℝ] Lp E 2 P)
    (dw : DenseRange ew) (dj : DenseRange ej)
    (hw : ∀ s, ‖Iw s‖ = ‖ew s‖) (hj : ∀ s, ‖Ij s‖ = ‖ej s‖)
    (orth : ∀ x y, ⟪Iw x, Ij y⟫_ℝ = 0)
    (Lw : Lp (E →L[ℝ] E) 2 τ →L[ℝ] Prw) (Lj : Lp (E →L[ℝ] E) 2 τ →L[ℝ] Prj)
    (X Z F : ℝ → Lp E 2 P)
    (hpath : ∀ u ∈ Icc 0 T, X u =ᵐ[P] path u)
    (zw : ∀ v, ⟪Z T, Iw v⟫_ℝ = 0) (zj : ∀ w, ⟪Z T, Ij w⟫_ℝ = 0)
    {Q K : ℝ → Lp (E →L[ℝ] E) 2 τ}
    (hQ : ∀ t, ∀ᵐ s ∂τ, Q t s = causal (fun _ ↦ ContinuousLinearMap.id ℝ E) t s)
    (hK : ∀ t, ∀ᵐ s ∂τ, K t s = causal R t s)
    (hInt : ∀ t ∈ Icc 0 T, IntervalIntegrable
      (drift (postcomposeL2 A) (fun j ↦ postcomposeL2 (B j)) h K) volume 0 t)
    (hJoint : ∀ t ∈ Icc 0 T, Integrable (Function.uncurry (kernelDrift A B h R))
      ((volume.restrict (Ioc 0 t)).prod τ))
    (hv : (Lw (K T) : Lp E 2 (BrownianEnergyMeasure (J := J) P T))
      =ᵐ[BrownianEnergyMeasure P T] fun q =>
        R (T-q.1) (C q.1 q.2.2 ((fun s => path s q.2.1).leftLim q.1)))
    (hw' : (Lj (K T) : Lp E 2 (JumpEnergyMeasure P ν T))
      =ᵐ[JumpEnergyMeasure P ν T] fun q =>
        R (T-q.1) (G q.1 q.2.2 ((fun s => path s q.2.1).leftLim q.1)))
    (hZ : Solves (A.compLpL 2 P) (fun j => (B j).compLpL 2 P) h T F Z)
    (hPast : ∀ t ≤ 0, X t = Z t) :
    let I := (completeIntegral ew Iw dw hw).toContinuousLinearMap.comp Lw +
      (completeIntegral ej Ij dj hj).toContinuousLinearMap.comp Lj
    (∀ v, I (postcomposeL2 A v) = A.compLpL 2 P (I v)) →
    (∀ j v, I (postcomposeL2 (B j) v) = (B j).compLpL 2 P (I v)) →
    Solves (A.compLpL 2 P) (fun j => (B j).compLpL 2 P) h T (F + I ∘ Q) X →
    (∫ ω, ‖path T ω‖^2 ∂P) = (∫ ω, ‖Z T ω‖^2 ∂P) +
      ∫ s in 0..T, ∫ ω, ((∑ j, ‖R (T-s) (C s j ((fun r => path r ω).leftLim s))‖^2) +
        ∫ u, ‖R (T-s) (G s u ((fun r => path r ω).leftLim s))‖^2 ∂ν) ∂P := by
  intro I hA hB hX
  have hFormula := eq_response_add_causal I A B h (A.compLpL 2 P)
    (fun j => (B j).compLpL 2 P) X Z F hR hh hA hB hT hQ hK hInt hJoint hX hZ hPast
  have hRep : X T = Z T + completeIntegral ew Iw dw hw (Lw (K T)) +
      completeIntegral ej Ij dj hj (Lj (K T)) := by
    have ht := hFormula (show T ∈ Icc 0 T from ⟨hT,le_rfl⟩)
    change X T = Z T + (completeIntegral ew Iw dw hw (Lw (K T)) +
      completeIntegral ej Ij dj hj (Lj (K T))) at ht
    simpa only [add_assoc] using ht
  have hnorm : (fun ω => ‖X T ω‖^2) =ᵐ[P] fun ω => ‖path T ω‖^2 :=
    (hpath T ⟨hT,le_rfl⟩).mono (fun ω he => congrArg (fun x : E => ‖x‖^2) he)
  rw [← integral_congr_ae hnorm]
  exact expected_energy_of_propagated_convolutions P ν hT R C G
    (fun s ω => (fun r => path r ω).leftLim s) Prw Prj
    ew ej Iw Ij dw dj hw hj orth zw zj (Lw (K T)) (Lj (K T)) hv hw' hRep

end

end PHYS20911.Section2

end

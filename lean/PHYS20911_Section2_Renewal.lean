import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

section

/-! Scalar fixed-delay counterexample, after the second moment renewal identity.
All integral transforms use Lebesgue measure on the positive half-line. -/
open MeasureTheory Set Filter
namespace PHYS20911.Section2
noncomputable section

def damp (p : ℝ) (f : ℝ → ℝ) (t : ℝ) := Real.exp (-p * t) * f t
def transform (p : ℝ) (f : ℝ → ℝ) := ∫ t in Ioi (0 : ℝ), damp p f t
def forward (f g : ℝ → ℝ) (t : ℝ) := ∫ s in 0..t, f s * g (t-s)

private theorem forward_damp (p : ℝ) (f g : ℝ → ℝ) (t : ℝ) :
    damp p (forward f g) t = forward (damp p f) (damp p g) t := by
  unfold damp forward
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  rw [show -p * t = -p * s + -p * (t-s) by ring, Real.exp_add]
  ring

theorem transform_forward {p : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn (damp p f) (Ioi 0)) (hg : IntegrableOn (damp p g) (Ioi 0)) :
    transform p (forward f g) = transform p f * transform p g := by
  unfold transform
  simp_rw [forward_damp]
  exact integral_posConvolution hf hg (ContinuousLinearMap.mul ℝ ℝ)

theorem integrable_damp_of_bound {p C : ℝ} (hp : 0 < p) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hC : ∀ t ∈ Ioi 0, |f t| ≤ C) :
    IntegrableOn (damp p f) (Ioi 0) := by
  have he := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp) 0).mul_const C
  apply he.mono' (by exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hf)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  simp only [damp, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hC t ht) (Real.exp_pos _).le

/-- Boundedness is incompatible with a renewal equation whose exponentially tilted
kernel has mass above one and whose forcing has positive transform. -/
theorem renewal_unbounded {p : ℝ} (hp : 0 < p) {m k f : ℝ → ℝ}
    (hm : AEStronglyMeasurable m (volume.restrict (Ioi 0)))
    (hm0 : ∀ t ∈ Ioi 0, 0 ≤ m t)
    (hk : IntegrableOn (damp p k) (Ioi 0))
    (hf : IntegrableOn (damp p f) (Ioi 0)) (hpos : 0 < transform p f)
    (hmass : 1 < transform p k)
    (hren : ∀ t ∈ Ioi 0, m t = f t + forward k m t) :
    ∀ C : ℝ, ∃ t ∈ Ioi 0, C < m t := by
  intro C
  by_contra! hbounded
  have him := integrable_damp_of_bound hp hm (C := C) (by
    intro t ht; simpa [abs_of_nonneg (hm0 t ht)] using hbounded t ht)
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hconv := (integrable_posConvolution hk him L).integrableOn (s := Ioi 0)
  have hc : IntegrableOn (damp p (forward k m)) (Ioi 0) := by
    apply hconv.congr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    rw [forward_damp, posConvolution, indicator_of_mem ht]
    rfl
  have eqn : transform p m = transform p f + transform p (forward k m) := by
    unfold transform
    rw [← integral_add hf hc]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    unfold damp
    rw [hren t ht, mul_add]
  rw [transform_forward hk him] at eqn
  have hnm : 0 ≤ transform p m := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact mul_nonneg (Real.exp_pos _).le (hm0 t ht)
  nlinarith [mul_nonneg (sub_nonneg.mpr hmass.le) hnm]

/-- Integral of a square gives the Cauchy-Schwarz lower bound. This version
uses the single fixed trial function needed for both rational certificates. -/
theorem kernel_lower {p l : ℝ} {r : ℝ → ℝ} (hq : 0 < 2*l-p)
    (hr : IntegrableOn (damp l r) (Ioi 0))
    (hk : IntegrableOn (damp p (fun t => r t ^ 2)) (Ioi 0)) :
    (2*l-p) * (transform l r)^2 ≤ transform p (fun t => r t^2) := by
  let q := 2*l-p
  let B := q * transform l r
  let e (t : ℝ) := Real.exp (-q*t)
  have he : IntegrableOn e (Ioi 0) := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0
  have hE : (∫ t in Ioi (0:ℝ), e t) = 1/q := by
    unfold e
    rw [integral_exp_mul_Ioi (a := -q) (neg_lt_zero.mpr hq)]
    simp
  have hs : 0 ≤ ∫ t in Ioi (0:ℝ),
      (damp p (fun u => r u^2) t - (2*B) * damp l r t + B^2 * e t) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t _
    have hsq := sq_nonneg (Real.exp (-(p/2)*t)*r t - B*Real.exp (-(q/2)*t))
    have h1 : Real.exp (-(p / 2) * t) ^ 2 = Real.exp (-p*t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(q / 2) * t) ^ 2 = e t := by
      rw [sq, ← Real.exp_add]; unfold e; congr 1; ring
    have h3 : Real.exp (-(p/2)*t) * Real.exp (-(q/2)*t) = Real.exp (-l*t) := by
      rw [← Real.exp_add]; congr 1; dsimp [q]; ring
    unfold damp
    nlinarith only [hsq, congrArg (fun x : ℝ => x * r t ^ 2) h1,
      congrArg (fun x : ℝ => B^2 * x) h2, congrArg (fun x : ℝ => (2*B*r t)*x) h3]
  have hdiff : IntegrableOn (fun t => damp p (fun u => r u^2) t - (2*B)* damp l r t) (Ioi 0) := hk.sub (hr.const_mul _)
  rw [integral_add hdiff (he.const_mul (B^2)),
      integral_sub hk (hr.const_mul _), integral_const_mul, integral_const_mul, hE] at hs
  change 0 ≤ transform p (fun t => r t ^ 2) - 2*B * transform l r + B^2*(1/q) at hs
  have hh : q * (transform l r)^2 = 2*B * transform l r - B^2*(1/q) := by
    dsimp [B]
    field_simp [show q ≠ 0 from ne_of_gt hq]
    ring
  change q * (transform l r)^2 ≤ _
  rw [hh]
  linarith

/-- Rational lower bounds from the characteristic transform at l=1/4. -/
theorem rational_kernel_certificates {r : ℝ → ℝ}
    (hr : IntegrableOn (damp (1/4) r) (Ioi 0))
    (h0 : IntegrableOn (damp 0 (fun t => r t^2)) (Ioi 0))
    (h1 : IntegrableOn (damp (1/64) (fun t => r t^2)) (Ioi 0))
    (hR : transform (1/4) r = 1/(1+1/4-(3/4)*Real.exp (-(1/4)))) :
    128/121 < transform 0 (fun t => r t^2) ∧
    124/121 < transform (1/64) (fun t => r t^2) := by
  have hlo := Real.add_one_lt_exp (x := -(1/4 : ℝ)) (by norm_num)
  have hhi : Real.exp (-(1/4:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hd : 0 < 1+(1/4:ℝ)-(3/4)*Real.exp (-(1/4)) := by linarith
  have hL : 16/11 < transform (1/4) r := by
    rw [hR, lt_div_iff₀ hd]; linarith
  have hs := mul_self_lt_mul_self (show (0:ℝ) ≤ 16/11 by norm_num) hL
  constructor
  · have := kernel_lower (p := 0) (l := 1/4) (by norm_num) hr h0
    nlinarith
  · have := kernel_lower (p := 1/64) (l := 1/4) (by norm_num) hr h1
    nlinarith

end
end PHYS20911.Section2

end

section

/-! Method of steps for x' = -x + (3/4) x(t-1), in integrating-factor form.
It applies both to signed histories and to the discontinuous extension of the
fundamental solution at zero. -/
open MeasureTheory Set
namespace PHYS20911.Section2
noncomputable section

def MildDelay (x : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → Real.exp t * x t = x 0 + (3/4)*∫ s in 0..t, Real.exp s * x (s-1)

private theorem barrier_deriv_bound :
    (3/4 : ℝ)*Real.exp (1/8) < 7/8 := by
  have hn := Real.add_one_lt_exp (x := -(1/8:ℝ)) (by norm_num)
  rw [Real.exp_neg] at hn
  have h := (lt_div_iff₀ (Real.exp_pos (1/8))).mp (show -(1/8:ℝ)+1 < 1 / Real.exp (1/8) by simpa [one_div] using hn)
  linarith

private theorem integral_barrier (t : ℝ) :
    (∫ s in 0..t, Real.exp ((7/8)*s)) = (Real.exp ((7/8)*t)-1)/(7/8) := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : (7/8:ℝ) ≠ 0)]
  simp [div_eq_inv_mul]

/-- Uniform deterministic exponential stability, including convergence from signed histories. -/
theorem deterministic_delay_bound {x : ℝ → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (hx : MildDelay x)
    (hi : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => Real.exp s * x (s-1)) volume 0 t)
    (hist : ∀ t ∈ Icc (-1) 0, |x t| ≤ H) :
    ∀ t, 0 ≤ t → |x t| ≤ H * Real.exp (-t/8) := by
  have step : ∀ n : ℕ, ∀ t : ℝ, -1 ≤ t → t ≤ n → |x t| ≤ H * Real.exp (-t/8) := by
    intro n
    induction n with
    | zero =>
      intro t ht ht0
      have ht' : t ≤ 0 := by exact_mod_cast ht0
      exact (hist t ⟨ht, ht'⟩).trans ((le_mul_of_one_le_right hH) (Real.one_le_exp_iff.mpr (by linarith)))
    | succ n ih =>
      intro t ht htn
      by_cases h : t ≤ n
      · exact ih t ht h
      have hpos : 0 ≤ t := (Nat.cast_nonneg n).trans (le_of_not_ge h)
      have h0 := hist 0 (by simp)
      have hbar : IntervalIntegrable (fun s : ℝ => (H * Real.exp (1/8)) * Real.exp ((7/8)*s)) volume 0 t :=
        (show Continuous _ by fun_prop).intervalIntegrable _ _
      have hmono : (∫ s in 0..t, |Real.exp s * x (s-1)|) ≤
          ∫ s in 0..t, (H*Real.exp (1/8))*Real.exp ((7/8)*s) := by
        apply intervalIntegral.integral_mono_on hpos (hi t hpos).abs hbar
        intro s hs
        have hsn : s-1 ≤ n := by
          push_cast at htn; linarith [hs.2]
        have hb := ih (s-1) (by linarith [hs.1]) hsn
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc
          _ ≤ Real.exp s*(H*Real.exp (-(s-1)/8)) :=
            mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
          _ = _ := by
            rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
            congr 2; ring
      rw [intervalIntegral.integral_const_mul, integral_barrier] at hmono
      have hvol := hx t hpos
      have heq : Real.exp t * |x t| = |x 0 + (3/4)*∫ s in 0..t, Real.exp s*x (s-1)| := by
        rw [← hvol, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hab := abs_add_le (x 0) ((3/4)*∫ s in 0..t, Real.exp s*x (s-1))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4)] at hab
      have hbound := (intervalIntegral.abs_integral_le_integral_abs (f := fun s => Real.exp s*x (s-1)) hpos).trans hmono
      have hweight : 0 ≤ H * (Real.exp ((7/8)*t) - 1) :=
        mul_nonneg hH (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith)))
      have hb := mul_le_mul_of_nonneg_right barrier_deriv_bound.le hweight
      have hfinal : Real.exp t * |x t| ≤ H * Real.exp ((7/8)*t) := by
        rw [heq]; nlinarith only [hab,hbound,h0,hb]
      apply le_of_mul_le_mul_left (a := Real.exp t) _ (Real.exp_pos _)
      calc
        _ ≤ _ := hfinal
        _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_ge t
  exact step n t (by linarith) hn

/-- Positivity of the fundamental response follows on each successive unit interval. -/
theorem deterministic_delay_nonneg {x : ℝ → ℝ} (hx : MildDelay x)
    (hist : ∀ t ∈ Icc (-1) 0, 0 ≤ x t) :
    ∀ t, 0 ≤ t → 0 ≤ x t := by
  have h : ∀ n : ℕ, ∀ t : ℝ, -1 ≤ t → t ≤ n → 0 ≤ x t := by
    intro n
    induction n with
    | zero => intro t ht ht0; exact hist t ⟨ht,by exact_mod_cast ht0⟩
    | succ n ih =>
      intro t ht htn
      by_cases hn : t ≤ n
      · exact ih t ht hn
      have ht0 : 0 ≤ t := (Nat.cast_nonneg n).trans (le_of_not_ge hn)
      have hI : 0 ≤ ∫ s in 0..t, Real.exp s*x (s-1) := by
        apply intervalIntegral.integral_nonneg ht0
        intro s hs
        apply mul_nonneg (Real.exp_pos _).le
        apply ih <;> push_cast at htn <;> linarith [hs.1, hs.2]
      exact nonneg_of_mul_nonneg_right (by rw [hx t ht0]; linarith [hist 0 (by simp)]) (Real.exp_pos t)
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_ge t
  exact h n t (by linarith) hn

end
end PHYS20911.Section2

end

section

/-! Composition of the deterministic delay and renewal arguments. The
stochastic input is the time-domain renewal identity for the moment.
All other assumptions specify the deterministic mild responses and basic regularity. -/
open MeasureTheory Set
namespace PHYS20911.Section2
noncomputable section

structure DelayResponse (x : ℝ → ℝ) : Prop where
  measurable : Measurable x
  mild : MildDelay x
  integrable : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => Real.exp s * x (s-1)) volume 0 t

private theorem transform_as_integral {p : ℝ} {f : ℝ → ℝ} (hf : ∀ t, t < 0 → f t = 0) :
    transform p f = ∫ t, damp p f t := by
  unfold transform
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  congr 1
  funext t
  by_cases ht : 0 ≤ t
  · exact indicator_of_mem ht _
  · rw [indicator_of_notMem ht, damp, hf t (lt_of_not_ge ht), mul_zero]

private theorem transform_delay {p : ℝ} {r : ℝ → ℝ} (hn : ∀ t, t < 0 → r t = 0) :
    transform p (fun t => r (t-1)) = Real.exp (-p) * transform p r := by
  rw [transform_as_integral (fun t ht => hn _ (by linarith)), transform_as_integral hn,
    ← integral_sub_right_eq_self (damp p r) 1, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  unfold damp
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem sq_damp_integrable {x : ℝ → ℝ} (hx : Measurable x) {p : ℝ} (hp : 0 ≤ p)
    (hb : ∀ t, 0 ≤ t → |x t| ≤ Real.exp (-t/8)) :
    IntegrableOn (damp p (fun t => x t^2)) (Ioi 0) := by
  have he := integrableOn_exp_mul_Ioi (a := -p-1/4) (by linarith) 0
  apply he.mono' (by unfold damp; fun_prop)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  change |Real.exp (-p*t)*x t^2| ≤ _
  rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  have hsq := mul_self_le_mul_self (abs_nonneg _) (hb t ht.le)
  rw [← sq, sq_abs] at hsq
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (Real.exp_pos (-p*t)).le
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

private theorem response_transform_quarter {r : ℝ → ℝ} (hr : DelayResponse r)
    (hn : ∀ t, t < 0 → r t = 0) (h0 : r 0 = 1)
    (hb : ∀ t, |r t| ≤ 1) :
    transform (1/4) r = 1/(1+1/4-(3/4)*Real.exp (-(1/4))) := by
  let p : ℝ := 1/4
  let v (t : ℝ) := r (t-1)
  let e (t : ℝ) := Real.exp (-t)
  have hv : IntegrableOn (damp p v) (Ioi 0) :=
    integrable_damp_of_bound (C := 1) (by norm_num [p]) ((hr.measurable.comp (by fun_prop)).aestronglyMeasurable) (fun t _ => hb _)
  have hde : damp p e = (fun t => Real.exp ((-p-1)*t)) := by
    funext t; unfold damp e; rw [← Real.exp_add]; congr 1; ring
  have he : IntegrableOn (damp p e) (Ioi 0) := by
    rw [hde]; exact integrableOn_exp_mul_Ioi (by norm_num [p]) 0
  have hE : transform p e = 4/5 := by
    unfold transform
    rw [hde, integral_exp_mul_Ioi (by norm_num [p] : -p-1 < 0)]
    norm_num [p]
  have htime : ∀ t, 0 ≤ t → r t = e t + (3/4)*forward v e t := by
    intro t ht
    apply mul_left_cancel₀ (Real.exp_pos t).ne'
    rw [hr.mild t ht,h0,mul_add]
    have h1 : Real.exp t * e t = 1 := by unfold e; rw [← Real.exp_add]; simp
    rw [h1]; congr 1
    rw [mul_left_comm]; congr 1
    unfold forward
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    unfold e v
    change Real.exp s * r (s-1) = Real.exp t * (r (s-1) * Real.exp (-(t-s)))
    rw [show Real.exp s = Real.exp t * Real.exp (-(t-s)) by rw [← Real.exp_add]; congr 1; ring]
    ring
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hconv := (integrable_posConvolution hv he L).integrableOn (s := Ioi 0)
  have hc : IntegrableOn (damp p (forward v e)) (Ioi 0) := by
    apply hconv.congr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    rw [show damp p (forward v e) t = forward (damp p v) (damp p e) t by
      unfold damp forward
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      rw [show -p*t = -p*s + -p*(t-s) by ring, Real.exp_add]; ring,
      posConvolution, indicator_of_mem ht]
    rfl
  have hid : transform p r = transform p e + (3/4)*transform p (forward v e) := by
    unfold transform
    rw [← integral_const_mul, ← integral_add he (hc.const_mul (3/4))]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    unfold damp
    rw [htime t ht.le]; ring
  rw [transform_forward hv he, hE, show transform p v = _ from transform_delay (p := p) hn] at hid
  change transform p r = 1/(1+p-(3/4)*Real.exp (-p))
  have hl : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num [p])
  apply (eq_div_iff (by dsimp [p]; linarith : 1+p-3/4*Real.exp (-p) ≠ 0)).2
  dsimp [p] at hid ⊢
  linarith only [hid]

/-- Strict mass certificates depend only on the deterministic fundamental solution. -/
theorem kernel_certificates_of_response {r : ℝ → ℝ} (hr : DelayResponse r)
    (hrneg : ∀ t, t < 0 → r t = 0) (hr0 : r 0 = 1) :
    128/121 < transform 0 (fun t => r t^2) ∧
    124/121 < transform (1/64) (fun t => r t^2) := by
  have hri : ∀ t ∈ Icc (-1) 0, |r t| ≤ 1 := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with h|h
    · simp [hrneg t h]
    · simp [h,hr0]
  have hrb := deterministic_delay_bound (H := 1) (by norm_num) hr.mild hr.integrable hri
  simp only [one_mul] at hrb
  have hr1 : ∀ t, |r t| ≤ 1 := by
    intro t
    rcases lt_or_ge t 0 with h|h
    · simp [hrneg t h]
    · exact (hrb t h).trans (Real.exp_le_one_iff.mpr (by linarith))
  have hsq := sq_damp_integrable hr.measurable (p := 1/64) (by norm_num) hrb
  exact rational_kernel_certificates
    (integrable_damp_of_bound (C := 1) (by norm_num) hr.measurable.aestronglyMeasurable (fun t _ => hr1 t))
    (sq_damp_integrable hr.measurable (p := 0) le_rfl hrb) hsq (response_transform_quarter hr hrneg hr0 hr1)

/-- Concrete scalar coefficients, unit delay, unit Brownian coefficient, unit
constant initial history. The kernel certificates and unbounded moment follow
from the actual time-domain deterministic and second-moment equations. -/
theorem fixed_delay_counterexample {r z m : ℝ → ℝ} (hr : DelayResponse r) (hz : DelayResponse z)
    (hrneg : ∀ t, t < 0 → r t = 0) (hr0 : r 0 = 1)
    (hz0 : ∀ t ∈ Icc (-1) 0, z t = 1)
    (hm : AEStronglyMeasurable m (volume.restrict (Ioi 0)))
    (hm0 : ∀ t ∈ Ioi 0, 0 ≤ m t)
    (hIto : ∀ t ∈ Ioi 0, m t = z t^2 + forward (fun u => r u^2) m t) :
    (128/121 < transform 0 (fun t => r t^2)) ∧
    (124/121 < transform (1/64) (fun t => r t^2)) ∧
    ∀ C : ℝ, ∃ t ∈ Ioi 0, C < m t := by
  have hri : ∀ t ∈ Icc (-1) 0, |r t| ≤ 1 := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with h|h
    · simp [hrneg t h]
    · simp [h,hr0]
  have hzi : ∀ t ∈ Icc (-1) 0, |z t| ≤ 1 := by intro t ht; simp [hz0 t ht]
  have hrb := deterministic_delay_bound (H := 1) (by norm_num) hr.mild hr.integrable hri
  have hzb := deterministic_delay_bound (H := 1) (by norm_num) hz.mild hz.integrable hzi
  simp only [one_mul] at hrb hzb
  have hsq := sq_damp_integrable hr.measurable (p := 1/64) (by norm_num) hrb
  have hcert := kernel_certificates_of_response hr hrneg hr0
  refine ⟨hcert.1, hcert.2, renewal_unbounded (p := 1/64) (by norm_num) hm hm0 hsq
    (sq_damp_integrable hz.measurable (by norm_num) hzb) ?_ (by linarith [hcert.2]) hIto⟩
  have hn : ∀ t ∈ Icc (-1) 0, 0 ≤ z t := by intro t ht; simp [hz0 t ht]
  have hp := deterministic_delay_nonneg hz.mild hn
  have hstrict : ∀ t, 0 ≤ t → 0 < z t := by
    intro t ht
    have hi0 : 0 ≤ ∫ s in 0..t, Real.exp s*z (s-1) := by
      apply intervalIntegral.integral_nonneg ht
      intro s hs
      apply mul_nonneg (Real.exp_pos _).le
      by_cases h : s-1 ≤ 0
      · exact hn _ ⟨by linarith [hs.1],h⟩
      · exact hp _ (le_of_not_ge h)
    have h := hz.mild t ht
    rw [hz0 0 (by simp)] at h
    exact pos_of_mul_pos_right (show 0 < Real.exp t*z t by linarith) (Real.exp_pos _).le
  unfold transform
  apply (integral_pos_iff_support_of_nonneg (fun t => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (sq_damp_integrable hz.measurable (p := 1/64) (by norm_num) hzb)).2
  apply lt_of_lt_of_le (b := (volume.restrict (Ioi 0)) (Ioi (0 : ℝ)))
  · simp [Measure.restrict_apply, measurableSet_Ioi]
  · apply measure_mono
    intro t ht
    exact (mul_pos (Real.exp_pos _) (sq_pos_of_pos (hstrict t ht.le))).ne'

/-- The linear scaling of solutions with constant histories transfers unbounded
unit-history moments to failure at the single squared threshold 1. -/
theorem small_constant_histories {m : ℝ → ℝ} {mom : ℝ → ℝ → ℝ}
    (hunb : ∀ C : ℝ, ∃ t ∈ Ioi 0, C < m t)
    (hscale : ∀ c t, 0 < t → mom c t = c^2 * m t) :
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ c < δ ∧ ∃ t ∈ Ioi 0, 1 < mom c t := by
  intro δ hδ
  let c := δ/2
  have hc : 0 < c := by dsimp [c]; linarith
  obtain ⟨t,ht,hm⟩ := hunb (1/c^2)
  exact ⟨c,hc,by dsimp [c];linarith,t,ht,by
    rw [hscale c t ht,mul_comm]
    exact (div_lt_iff₀ (sq_pos_of_pos hc)).mp hm⟩

end
end PHYS20911.Section2

end

section

/-! Explicit construction by finite method-of-steps iterates. At a fixed time
the iterates stabilize after its natural ceiling. -/
open MeasureTheory Set Filter
open scoped Topology
namespace PHYS20911.Section2
noncomputable section

private def delayStep (v : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  if t < 0 then v else Real.exp (-t) * (1+(3/4)*∫ s in 0..t, Real.exp s*f (s-1))

private def approx (v : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t => if t < 0 then v else 1
  | n+1 => delayStep v (approx v n)

/-- v=0 gives the fundamental solution; v=1 gives the unit-history response. -/
def scalarResponse (v t : ℝ) := approx v ⌈t⌉₊ t

private theorem local_integrability {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ t, f t ∈ Icc 0 1) (a b : ℝ) :
    IntervalIntegrable (fun s => Real.exp s*f (s-1)) volume a b := by
  rw [intervalIntegrable_iff]
  have he := Real.continuous_exp.intervalIntegrable (μ := volume) a b
  rw [intervalIntegrable_iff] at he
  apply he.mono' (by fun_prop)
  filter_upwards with s
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_nonneg (hb _).1]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (hb _).2

private theorem approx_regular {v : ℝ} (hv : v ∈ Icc 0 1) (n : ℕ) :
    Measurable (approx v n) ∧ ∀ t, approx v n t ∈ Icc 0 1 := by
  induction n with
  | zero =>
    constructor
    · exact measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    · intro t; simp only [approx]; split <;> first | exact hv | exact ⟨zero_le_one,le_rfl⟩
  | succ n ih =>
    let f := approx v n
    have hc := intervalIntegral.continuous_primitive (local_integrability ih.1 ih.2) 0
    constructor
    · unfold approx delayStep
      apply measurable_const.ite (measurableSet_lt measurable_id measurable_const)
      fun_prop
    · intro t
      change delayStep v f t ∈ Icc 0 1
      unfold delayStep
      split_ifs with h
      · exact hv
      have ht := le_of_not_gt h
      have hnn : 0 ≤ ∫ s in 0..t, Real.exp s*f (s-1) := by
        apply intervalIntegral.integral_nonneg ht
        intro s _; exact mul_nonneg (Real.exp_pos _).le (ih.2 _).1
      have hle : (∫ s in 0..t, Real.exp s*f (s-1)) ≤ ∫ s in 0..t, Real.exp s := by
        apply intervalIntegral.integral_mono_on ht (local_integrability ih.1 ih.2 ..)
          (Real.continuous_exp.intervalIntegrable ..)
        intro s _; exact mul_le_of_le_one_right (Real.exp_pos _).le (ih.2 _).2
      simp at hle
      constructor
      · exact mul_nonneg (Real.exp_pos _).le (by linarith)
      · rw [Real.exp_neg, ← div_eq_inv_mul]
        apply (div_le_iff₀ (Real.exp_pos _)).2
        linarith [Real.one_le_exp_iff.mpr ht]

private theorem approx_agree (v : ℝ) : ∀ n : ℕ, ∀ t : ℝ, t ≤ n →
    approx v (n+1) t = approx v n t := by
  intro n
  induction n with
  | zero =>
    intro t ht
    rcases lt_or_eq_of_le (show t ≤ 0 by exact_mod_cast ht) with h|rfl
    · simp [approx,delayStep,h]
    · simp [approx,delayStep]
  | succ n ih =>
    intro t ht
    change delayStep v (approx v (n+1)) t = delayStep v (approx v n) t
    unfold delayStep
    split_ifs with h
    · rfl
    have ht0 := le_of_not_gt h
    congr 3
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht0] at hs
    dsimp only
    rw [ih (s-1) (by push_cast at ht; linarith [hs.2])]

private theorem approx_stable (v t : ℝ) {k n : ℕ} (ht : t ≤ k) (hn : k ≤ n) :
    approx v n t = approx v k t := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
      rw [approx_agree v n t (ht.trans (by exact_mod_cast hn)),ih]

private theorem actual_eq (v t : ℝ) {n : ℕ} (ht : t ≤ n) :
    scalarResponse v t = approx v n t :=
  (approx_stable v t (Nat.le_ceil t) (Nat.ceil_le.mpr ht)).symm

theorem scalarResponse_spec {v : ℝ} (hv : v ∈ Icc 0 1) :
    DelayResponse (scalarResponse v) ∧ (∀ t, t < 0 → scalarResponse v t = v) ∧
    scalarResponse v 0 = 1 := by
  have hb : ∀ t, scalarResponse v t ∈ Icc 0 1 := fun t => (approx_regular hv _).2 t
  have hm : Measurable (scalarResponse v) := by
    apply measurable_of_tendsto_metrizable (fun n => (approx_regular hv n).1)
    apply tendsto_pi_nhds.2
    intro t
    apply tendsto_const_nhds.congr'
    exact eventually_atTop.2 ⟨⌈t⌉₊,fun n hn => actual_eq v t ((Nat.le_ceil t).trans (by exact_mod_cast hn))⟩
  have h0 : scalarResponse v 0 = 1 := by simp [scalarResponse,approx]
  refine ⟨⟨hm,?_,fun t _ => local_integrability hm hb 0 t⟩,?_,h0⟩
  · intro t ht
    let n := ⌈t⌉₊
    have htn : t ≤ n := Nat.le_ceil _
    have ht1 : t ≤ (n+1 : ℕ) := htn.trans (by exact_mod_cast Nat.le_succ n)
    rw [actual_eq v t ht1]
    change Real.exp t * delayStep v (approx v n) t = _
    rw [delayStep,ite_eq_right (not_lt.mpr ht), ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero,one_mul,h0]
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    dsimp only
    rw [actual_eq v (s-1) (n := n) (by linarith [hs.2])]
  · intro t ht
    rw [actual_eq v t (n := 0) (by exact_mod_cast ht.le)]
    simp [approx,ht]

/-- The constructed mild responses solve the original differential delay
equation almost everywhere on every bounded positive-time interval. -/
theorem DelayResponse.hasDerivAt_ae {x : ℝ → ℝ} (hx : DelayResponse x) (T : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt x (-x t+(3/4)*x (t-1)) t := by
  let f (t : ℝ) := x 0+(3/4)*∫ s in 0..t, Real.exp s*x (s-1)
  have heq : ∀ t, 0 ≤ t → x t = Real.exp (-t)*f t := by
    intro t ht
    change x t = Real.exp (-t)*(x 0+(3/4)*∫ s in 0..t, Real.exp s*x (s-1))
    rw [← hx.mild t ht, ← mul_assoc, ← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [(hx.integrable T hT).ae_hasDerivAt_integral] with t hd ht
  have htU : t ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨ht.1.le,ht.2.le⟩
  have hdf : HasDerivAt f ((3/4)*(Real.exp t*x (t-1))) t :=
    ((hd htU 0 (by simp)).const_mul (3/4)).const_add (x 0)
  have hne := ((hasDerivAt_id t).neg.exp).mul hdf
  have hpr : Real.exp (-t)*Real.exp t = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hid : (Real.exp (-t) * -1)*f t + Real.exp (-t)*((3/4)*(Real.exp t*x (t-1))) =
      -x t+(3/4)*x (t-1) := by
    rw [heq t ht.1.le]
    linear_combination ((3/4)*x (t-1))*hpr
  rw [← hid]
  apply hne.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht.1] with s hs
  exact heq s hs.le

/-- Concrete kernels exist. Given a moment satisfying the Itô renewal identity
for these functions, its range on positive times is unbounded. -/
theorem scalar_counterexample_concrete :
    let r := scalarResponse 0
    let z := scalarResponse 1
    128/121 < transform 0 (fun t => r t^2) ∧
    124/121 < transform (1/64) (fun t => r t^2) ∧
    ∀ m : ℝ → ℝ, AEStronglyMeasurable m (volume.restrict (Ioi 0)) →
      (∀ t ∈ Ioi 0, 0 ≤ m t) →
      (∀ t ∈ Ioi 0, m t = z t^2 + forward (fun u => r u^2) m t) →
      ∀ C : ℝ, ∃ t ∈ Ioi 0, C < m t := by
  have hr := scalarResponse_spec (v := 0) (by constructor <;> norm_num)
  have hz := scalarResponse_spec (v := 1) (by constructor <;> norm_num)
  have hzi : ∀ t ∈ Icc (-1) 0, scalarResponse 1 t = 1 := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with h|rfl
    · exact hz.2.1 t h
    · exact hz.2.2
  exact ⟨(kernel_certificates_of_response hr.1 hr.2.1 hr.2.2).1,
    (kernel_certificates_of_response hr.1 hr.2.1 hr.2.2).2,
    fun m hm hn hi => (fixed_delay_counterexample hr.1 hz.1 hr.2.1 hr.2.2 hzi hm hn hi).2.2⟩

/-- Stochastic boundary of the scalar proof. Y is the Brownian convolution in
the variation-of-constants formula. Centering and the Brownian isometry are
explicit inputs. The renewal equation and the unboundedness of the expectation
are consequences, not hypotheses. -/
theorem stochastic_moment_unbounded {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℝ)
    (hX : Measurable (Function.uncurry X))
    (hvar : ∀ t, 0 < t → ∀ᵐ ω ∂P, X t ω = scalarResponse 1 t + Y t ω)
    (hcenter : ∀ t, 0 < t → ∫ ω, Y t ω ∂P = 0)
    (hY : ∀ t, 0 < t → Integrable (Y t) P)
    (hY2 : ∀ t, 0 < t → Integrable (fun ω => Y t ω ^ 2) P)
    (hiso : ∀ t, 0 < t → (∫ ω, Y t ω ^ 2 ∂P) =
      forward (fun u => scalarResponse 0 u ^ 2) (fun s => ∫ ω, X s ω ^2 ∂P) t) :
    ∀ C : ℝ, ∃ t ∈ Ioi 0, C < ∫ ω, X t ω ^ 2 ∂P := by
  let m (t : ℝ) := ∫ ω, X t ω ^ 2 ∂P
  have hm : StronglyMeasurable m := ((hX.pow_const 2).stronglyMeasurable).integral_prod_right' (ν := P)
  apply scalar_counterexample_concrete.2.2 m hm.aestronglyMeasurable
    (fun t _ => integral_nonneg (fun ω => sq_nonneg (X t ω)))
  intro t ht
  let z := scalarResponse 1 t
  have hy : Integrable (fun ω => (2*z)*Y t ω) P := (hY t ht).const_mul _
  have hlin : Integrable (fun ω => z^2 + (2*z)*Y t ω) P := (integrable_const _).add hy
  calc
    m t = ∫ ω, (z^2 + (2*z)*Y t ω) + Y t ω ^ 2 ∂P := by
      apply integral_congr_ae
      filter_upwards [hvar t ht] with ω hω
      rw [hω]; dsimp [z]; ring
    _ = _ := by
      rw [integral_add hlin (hY2 t ht), integral_add (integrable_const _) hy,
        integral_const, integral_const_mul, hcenter t ht,hiso t ht]
      simp [z,m]


/-- Linearity at the level of random solutions gives the exact scaling of
second moments and a fixed exit level for arbitrarily small constant histories. -/
theorem stochastic_small_histories {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → ℝ) (Xc : ℝ → ℝ → Ω → ℝ)
    (hlin : ∀ c t, 0 < t → ∀ᵐ ω ∂P, Xc c t ω = c*X t ω)
    (hunb : ∀ C : ℝ, ∃ t ∈ Ioi 0, C < ∫ ω, X t ω ^ 2 ∂P) :
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ c < δ ∧
      ∃ t ∈ Ioi 0, 1 < ∫ ω, Xc c t ω ^2 ∂P := by
  apply small_constant_histories hunb
  intro c t ht
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hlin c t ht] with ω hω
  rw [hω,mul_pow]

end
end PHYS20911.Section2

end

section

/-! The averaged-power criterion for the deterministic second-moment inequality.
The stochastic variation of constants and isometries are the input of this reduction. -/
open MeasureTheory Set Filter
open scoped Topology
namespace PHYS20911.Section2
noncomputable section

/-- Gronwall for an integrable, time-dependent coefficient, including measurable
coefficients. The inequality for the original function is pointwise. -/
theorem integral_gronwall {b a : ℝ → ℝ} {K T : ℝ} (hT : 0 ≤ T)
    (ha : IntervalIntegrable a volume 0 T)
    (hab : IntervalIntegrable (fun s => a s * b s) volume 0 T)
    (ha0 : ∀ s ∈ Icc 0 T, 0 ≤ a s)
    (hb : ∀ s ∈ Icc 0 T, b s ≤ K + ∫ u in 0..s, a u * b u) :
    b T ≤ K * Real.exp (∫ s in 0..T, a s) := by
  let P (x : ℝ) := ∫ u in 0..x, a u
  let F (x : ℝ) := K + ∫ u in 0..x, a u * b u
  let J (x : ℝ) := F x * Real.exp (-P x)
  have hp : AbsolutelyContinuousOnInterval P 0 T :=
    ha.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => K) 0 T :=
    (contDiff_const.contDiffOn (𝕜 := ℝ) (n := 1)).absolutelyContinuousOnInterval
  have hf : AbsolutelyContinuousOnInterval F 0 T :=
    hc.add (hab.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  obtain ⟨C, hC⟩ := hp.neg.exists_bound
  obtain ⟨L, hL⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
    (by decide) (convex_Icc (-C) C) isCompact_Icc
  have he : AbsolutelyContinuousOnInterval (fun x => Real.exp (-P x)) 0 T := by
    apply hL.comp_absolutelyContinuousOnInterval _ hp.neg
    intro x hx
    simpa only [Real.norm_eq_abs, abs_le, Pi.neg_apply, mem_Icc] using hC x hx
  have hj : AbsolutelyContinuousOnInterval J 0 T := hf.mul he
  have hd : (∫ x in 0..T, deriv J x) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hT]
    apply integral_nonpos_of_ae
    change ∀ᵐ x ∂volume.restrict (Ioc 0 T), deriv J x ≤ 0
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ha.ae_hasDerivAt_integral, hab.ae_hasDerivAt_integral] with x hx hy hxI
    have hI : x ∈ Icc 0 T := ⟨hxI.1.le, hxI.2⟩
    have hU : x ∈ uIcc 0 T := by rwa [uIcc_of_le hT]
    have dp : HasDerivAt P (a x) x := hx hU 0 (by simp)
    have df : HasDerivAt F (a x * b x) x := by
      simpa [F] using (hy hU 0 (by simp)).const_add K
    have dJ := df.mul dp.neg.exp
    change deriv J x ≤ 0
    rw [show deriv J x = _ from dJ.deriv]
    have hn := mul_nonpos_of_nonneg_of_nonpos (ha0 x hI) (sub_nonpos.mpr (hb x hI))
    have hF : a x * (b x - F x) ≤ 0 := hn
    simp only [Pi.neg_apply]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hF (Real.exp_pos (-P x)).le]
  rw [hj.integral_deriv_eq_sub] at hd
  have h0 : J 0 = K := by simp [J, P, F]
  have hfin : F T * Real.exp (-P T) ≤ K := by change J T ≤ K; linarith
  have hmul := mul_le_mul_of_nonneg_right hfin (Real.exp_pos (P T)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact (hb T ⟨hT, le_rfl⟩).trans hmul

/-- Pointwise power estimate for any locally integrable power and power-times-moment.
The kernel bound has prefactor M and decay rate η. -/
theorem moment_bound {m ρ : ℝ → ℝ} {M η D H : ℝ}
    (hρ : ∀ t, 0 ≤ t → 0 ≤ ρ t)
    (hi : ∀ T, 0 ≤ T → IntervalIntegrable ρ volume 0 T)
    (him : ∀ T, 0 ≤ T → IntervalIntegrable (fun s => ρ s * m s) volume 0 T)
    (hiso : ∀ t, 0 ≤ t → m t ≤ D^2 * H^2 * Real.exp (-2*η*t) +
      M^2 * ∫ s in 0..t, Real.exp (-2*η*(t-s)) * ρ s * m s)
    (t : ℝ) (ht : 0 ≤ t) :
    m t ≤ D^2 * H^2 * Real.exp (-2*η*t + M^2 * ∫ s in 0..t, ρ s) := by
  let b (s : ℝ) := Real.exp (2*η*s) * m s
  let a (s : ℝ) := M^2 * ρ s
  have ha : IntervalIntegrable a volume 0 t := (hi t ht).const_mul _
  have hx : Continuous (fun s : ℝ => M^2 * Real.exp (2*η*s)) := by fun_prop
  have hab : IntervalIntegrable (fun s => a s * b s) volume 0 t := by
    convert (him t ht).continuousOn_mul hx.continuousOn using 1
    ext s; dsimp [a,b]; ring
  have hvol : ∀ s ∈ Icc 0 t, b s ≤ D^2*H^2 + ∫ u in 0..s, a u*b u := by
    intro s hs
    have hh := mul_le_mul_of_nonneg_left (hiso s hs.1) (Real.exp_pos (2*η*s)).le
    rw [mul_add] at hh
    refine hh.trans_eq ?_
    congr 1
    · rw [mul_left_comm, ← Real.exp_add, show 2*η*s + -2*η*s = 0 by ring,
        Real.exp_zero, mul_one]
    · rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u _
      dsimp [a,b]
      rw [show 2*η*u = 2*η*s + -2*η*(s-u) by ring, Real.exp_add]
      ring
  have hg := integral_gronwall ht ha hab (fun s hs => mul_nonneg (sq_nonneg _) (hρ s hs.1)) hvol
  change Real.exp (2*η*t) * m t ≤ _ at hg
  have hrw : (∫ s in 0..t, a s) = M^2 * ∫ s in 0..t, ρ s :=
    intervalIntegral.integral_const_mul _ _
  rw [hrw] at hg
  have hh := mul_le_mul_of_nonneg_right hg (Real.exp_pos (-(2*η*t))).le
  calc
    m t = Real.exp (2*η*t) * m t * Real.exp (-(2*η*t)) := by
      rw [mul_right_comm, ← Real.exp_add]; simp
    _ ≤ _ := hh
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- A finite real limsup is expressed together with eventual boundedness; this
excludes the junk real value of `Filter.limsup` on unbounded functions. The
constant is independent of the history amplitude H. -/
theorem exponential_envelope {ρ : ℝ → ℝ} {M η : ℝ} (hM : 0 < M)
    (hρ : ∀ t, 0 ≤ t → 0 ≤ ρ t)
    (hi : ∀ T, 0 ≤ T → IntervalIntegrable ρ volume 0 T)
    (hfinite : atTop.IsBoundedUnder (· ≤ ·) (fun t : ℝ => (∫ s in 0..t, ρ s)/t))
    (hgap : M^2 * limsup (fun t : ℝ => (∫ s in 0..t, ρ s)/t) atTop < 2*η) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ t : ℝ, 0 ≤ t →
      Real.exp (-2*η*t + M^2*(∫ s in 0..t, ρ s)) ≤ C * Real.exp (-γ*t) := by
  let μ := limsup (fun t : ℝ => (∫ s in 0..t, ρ s)/t) atTop
  have hm : 0 < M^2 := sq_pos_of_pos hM
  have hg : μ < 2*η/M^2 := (lt_div_iff₀ hm).mpr (by dsimp [μ]; linarith)
  obtain ⟨q,hq1,hq2⟩ := exists_between hg
  let γ := 2*η-M^2*q
  have hγ : 0 < γ := by dsimp [γ]; have := (lt_div_iff₀ hm).mp hq2; linarith
  obtain ⟨T,hT⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hq1 hfinite)
  let S := max 1 T
  have hS : 0 ≤ S := le_trans zero_le_one (le_max_left _ _)
  let K := M^2 * (∫ s in 0..S, ρ s) + |γ-2*η| * S
  refine ⟨Real.exp (max 0 K), γ, Real.exp_pos _, hγ, ?_⟩
  intro t ht
  rw [← Real.exp_add, Real.exp_le_exp]
  by_cases hs : S ≤ t
  · have hpos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_left 1 T).trans hs)
    have hq := (div_lt_iff₀ hpos).mp (hT t ((le_max_right 1 T).trans hs))
    dsimp [γ]
    nlinarith [mul_lt_mul_of_pos_left hq hm, le_max_left 0 K]
  · have hts : t ≤ S := le_of_not_ge hs
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 S)] ρ := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
      exact hρ x hx.1.le
    have hb := intervalIntegral.integral_mono_interval (le_refl 0) ht hts hnn (hi S hS)
    have hlin : (γ-2*η)*t ≤ |γ-2*η| * S :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) ht).trans
        (mul_le_mul_of_nonneg_left hts (abs_nonneg _))
    have hK : K ≤ max 0 K := le_max_right _ _
    dsimp [K] at hK
    nlinarith [mul_le_mul_of_nonneg_left hb hm.le]

/-- Exponential mean-square bound with constants uniform over all moment
functions and all nonnegative history amplitudes satisfying the isometry bound.
The constants are allowed to depend on the power profile starting at zero. -/
theorem averaged_power_criterion {ρ : ℝ → ℝ} {M η D : ℝ} (hM : 1 ≤ M)
    (hρ : ∀ t, 0 ≤ t → 0 ≤ ρ t)
    (hi : ∀ T, 0 ≤ T → IntervalIntegrable ρ volume 0 T)
    (hfinite : atTop.IsBoundedUnder (· ≤ ·) (fun t : ℝ => (∫ s in 0..t, ρ s)/t))
    (hgap : M^2 * limsup (fun t : ℝ => (∫ s in 0..t, ρ s)/t) atTop < 2*η) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ (m : ℝ → ℝ) (H : ℝ),
      (∀ T, 0 ≤ T → IntervalIntegrable (fun s => ρ s * m s) volume 0 T) →
      (∀ t, 0 ≤ t → m t ≤ D^2 * H^2 * Real.exp (-2*η*t) +
        M^2 * ∫ s in 0..t, Real.exp (-2*η*(t-s)) * ρ s * m s) →
      ∀ t, 0 ≤ t → m t ≤ C * H^2 * Real.exp (-γ*t) := by
  obtain ⟨K,γ,hK,hγ,henv⟩ := exponential_envelope (lt_of_lt_of_le zero_lt_one hM) hρ hi hfinite hgap
  refine ⟨(1+D^2)*K,γ,by positivity,hγ,?_⟩
  intro m H hm hvol t ht
  have hb := moment_bound hρ hi hm hvol t ht
  have h := mul_le_mul_of_nonneg_left (henv t ht) (mul_nonneg (sq_nonneg D) (sq_nonneg H))
  exact hb.trans (h.trans (by nlinarith only [mul_nonneg (mul_nonneg hK.le (sq_nonneg H)) (Real.exp_pos (-γ*t)).le]))

/-- For the scalar example, the noise-power integral diverges, while its
time average is exactly one and hence below the delay-free threshold two. -/
theorem constant_power_of_counterexample :
    Tendsto (fun t : ℝ => ∫ _ in 0..t, (1:ℝ)) atTop atTop ∧
    (∀ t : ℝ, 0 < t → (∫ _ in 0..t, (1:ℝ))/t = 1) ∧ (1:ℝ) < 2 := by
  refine ⟨?_,?_,by norm_num⟩
  · have heq : (fun t : ℝ => ∫ _ in 0..t, (1:ℝ)) = id := by funext t; simp
    rw [heq]
    exact tendsto_id
  · intro t ht; simp [ht.ne']


end
end PHYS20911.Section2

end

section

/-! Operator and history bounds for the delayed Brownian/compensated-Poisson
model. Operators on an L² space may be used for the deterministic history
estimate. No stochastic integral is postulated as a new axiom. -/
open MeasureTheory Set Filter
namespace PHYS20911.Section2
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J U : Type*} [Fintype J] [MeasurableSpace U]

/-- Covariance power in quadratic-form notation, with the jump compensator ν.
Finite-dimensional matrices act as continuous linear maps. -/
def noiseEnergy (ν : Measure U) (C : J → E →L[ℝ] E) (G : U → E →L[ℝ] E) (v : E) :=
  (∑ j, ‖C j v‖^2) + ∫ u, ‖G u v‖^2 ∂ν

def propagatedEnergy (ν : Measure U) (R : E →L[ℝ] E)
    (C : J → E →L[ℝ] E) (G : U → E →L[ℝ] E) (v : E) :=
  (∑ j, ‖R (C j v)‖^2) + ∫ u, ‖R (G u v)‖^2 ∂ν

theorem propagated_energy_le (ν : Measure U) (R : E →L[ℝ] E)
    (C : J → E →L[ℝ] E) (G : U → E →L[ℝ] E) (v : E) {ρ K : ℝ} (hR : ‖R‖ ≤ K)
    (hj : Integrable (fun u => ‖G u v‖^2) ν) (hpow : noiseEnergy ν C G v ≤ ρ * ‖v‖^2) :
    propagatedEnergy ν R C G v ≤ K^2 * ρ * ‖v‖^2 := by
  have hn : ∀ w : E, ‖R w‖^2 ≤ K^2 * ‖w‖^2 := by
    intro w
    rw [← mul_pow]
    have h := (R.le_opNorm w).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg w))
    exact pow_le_pow_left₀ (norm_nonneg _) h _
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hn (C j v))
  have hi := integral_mono_of_nonneg (μ := ν)
    (Eventually.of_forall (fun u => sq_nonneg ‖R (G u v)‖))
    (hj.const_mul (K^2)) (Eventually.of_forall (fun u => hn (G u v)))
  rw [← Finset.mul_sum] at hs
  rw [integral_const_mul] at hi
  unfold propagatedEnergy
  calc
    _ ≤ _ := add_le_add hs hi
    _ = K^2 * noiseEnergy ν C G v := by unfold noiseEnergy; ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)

/-- Bound the deterministic response in any normed linear space. In L², H
is a uniform bound on the L² norm of individual history values. -/
theorem history_response_bound {I : Type*} [Fintype I] (R : ℝ → E →L[ℝ] E)
    (B : I → E →L[ℝ] E) (h : I → ℝ) (φ : ℝ → E) {M η H : ℝ}
    (hM : 0 ≤ M) (hη : 0 < η) (_hH : 0 ≤ H) (hh : ∀ i, 0 ≤ h i)
    (hR : ∀ t, 0 ≤ t → ‖R t‖ ≤ M*Real.exp (-η*t)) (hRneg : ∀ t, t < 0 → R t = 0)
    (hφ0 : ‖φ 0‖ ≤ H) (hφ : ∀ i s, s ∈ Icc (-h i) 0 → ‖φ s‖ ≤ H)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖R t (φ 0) + ∑ i, ∫ s in (-h i)..0, R (t-h i-s) (B i (φ s))‖ ≤
      (M * (1+∑ i, ‖B i‖*((Real.exp (η*h i)-1)/η))) * H * Real.exp (-η*t) := by
  have hRall : ∀ u, ‖R u‖ ≤ M*Real.exp (-η*u) := by
    intro u
    rcases lt_or_ge u 0 with hu|hu
    · rw [hRneg u hu,norm_zero]; positivity
    · exact hR _ hu
  have hfirst := ((R t).le_opNorm (φ 0)).trans
    (mul_le_mul (hR t ht) hφ0 (norm_nonneg _) (mul_nonneg hM (Real.exp_pos _).le))
  have hi : ∀ i, ‖∫ s in (-h i)..0, R (t-h i-s) (B i (φ s))‖ ≤
      (M*H*Real.exp (-η*t)) * (‖B i‖*((Real.exp (η*h i)-1)/η)) := by
    intro i
    let A := M * H * ‖B i‖ * Real.exp (-η*t) * Real.exp (η*h i)
    have hle : ∀ s ∈ Icc (-h i) 0,
        ‖R (t-h i-s) (B i (φ s))‖ ≤ A*Real.exp (η*s) := by
      intro s hs
      have hb := ((B i).le_opNorm (φ s)).trans (mul_le_mul_of_nonneg_left (hφ i s hs) (norm_nonneg _))
      calc
        _ ≤ _ := ((R (t-h i-s)).le_opNorm _).trans (mul_le_mul (hRall _) hb
          (norm_nonneg _) (mul_nonneg hM (Real.exp_pos _).le))
        _ = _ := by
          unfold A
          rw [show -η*(t-h i-s) = -η*t + η*h i + η*s by ring, Real.exp_add, Real.exp_add]
          ring
    have hab : -h i ≤ 0 := neg_nonpos.mpr (hh i)
    have hmajor : IntervalIntegrable (fun s => A*Real.exp (η*s)) volume (-h i) 0 :=
      (show Continuous _ by fun_prop).intervalIntegrable _ _
    have hbnd := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun s => R (t-h i-s) (B i (φ s))) hab
    conv_rhs at hbnd => rw [intervalIntegral.integral_of_le hab]
    have hmono := setIntegral_mono_of_nonneg (μ := volume) (s := Ioc (-h i) 0)
      (fun s _ => norm_nonneg (R (t-h i-s) (B i (φ s)))) (fun s hs => hle s ⟨hs.1.le,hs.2⟩) hmajor.1
    conv_rhs at hmono => rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left Real.exp hη.ne']
    simp at hmono
    refine hbnd.trans (hmono.trans_eq ?_)
    dsimp [A]
    rw [Real.exp_neg (η*h i)]
    field_simp [Real.exp_ne_zero, hη.ne']
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add hfirst ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hi i)))
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- The same formula on genuine L² histories, retaining the norms of the physical
operators B_i and the given physical resolvent bound. The L²-norm of the history
is bounded separately for each θ. -/
theorem history_L2_bound {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω)
    (R : ℝ → E →L[ℝ] E) (B : I → E →L[ℝ] E) (h : I → ℝ)
    (φ : ℝ → Lp E 2 P) {M η H : ℝ}
    (hM : 0 ≤ M) (hη : 0 < η) (hH : 0 ≤ H) (hh : ∀ i, 0 ≤ h i)
    (hR : ∀ t, 0 ≤ t → ‖R t‖ ≤ M*Real.exp (-η*t)) (hRneg : ∀ t, t < 0 → R t = 0)
    (hφ0 : ‖φ 0‖ ≤ H) (hφ : ∀ i s, s ∈ Icc (-h i) 0 → ‖φ s‖ ≤ H)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖(R t).compLpL 2 P (φ 0) +
      ∑ i, ∫ s in (-h i)..0, (R (t-h i-s)).compLpL 2 P ((B i).compLpL 2 P (φ s))‖ ≤
      (M * (1+∑ i, ‖B i‖*((Real.exp (η*h i)-1)/η))) * H * Real.exp (-η*t) := by
  let R' (s : ℝ) := (R s).compLpL 2 P
  let B' (i : I) := (B i).compLpL 2 P
  have hR' : ∀ s, 0 ≤ s → ‖R' s‖ ≤ M*Real.exp (-η*s) := fun s hs =>
    ((R s).norm_compLpL_le).trans (hR s hs)
  have hn : ∀ s, s < 0 → R' s = 0 := by
    intro s hs
    apply norm_le_zero_iff.mp
    exact ((R s).norm_compLpL_le).trans (by rw [hRneg s hs,norm_zero])
  apply (history_response_bound R' B' h φ hM hη hH hh hR' hn hφ0 hφ t ht).trans
  gcongr with i
  · exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hη.le (hh _)))) hη.le
  · exact (B i).norm_compLpL_le

/-- Operator power estimate composed with the actual expected Brownian/jump
energy identity. X is the predictable left state. Its second moment agrees
with the time-t moment for Lebesgue-almost every time. -/
theorem moment_inequality_of_isometry {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Measure U) (R : ℝ → E →L[ℝ] E) (C : ℝ → J → E →L[ℝ] E)
    (G : ℝ → U → E →L[ℝ] E) (X : ℝ → Ω → E) (m z₂ ρ : ℝ → ℝ) {M η D H : ℝ}
    (hR : ∀ t, 0 ≤ t → ‖R t‖ ≤ M * Real.exp (-η*t))
    (hj : ∀ s v, Integrable (fun u => ‖G s u v‖^2) ν)
    (hpow : ∀ s v, noiseEnergy ν (C s) (G s) v ≤ ρ s * ‖v‖^2)
    (hX : ∀ s, Integrable (fun ω => ‖X s ω‖^2) P)
    (hleft : ∀ᵐ s ∂volume, 0 ≤ s → ∫ ω, ‖X s ω‖^2 ∂P = m s)
    (hlocal : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => ρ s*m s) volume 0 t)
    (hz : ∀ t, 0 ≤ t → z₂ t ≤ D^2*H^2*Real.exp (-2*η*t))
    (hiso : ∀ t, 0 ≤ t → m t = z₂ t +
      ∫ s in 0..t, ∫ ω, propagatedEnergy ν (R (t-s)) (C s) (G s) (X s ω) ∂P)
    (t : ℝ) (ht : 0 ≤ t) :
    m t ≤ D^2*H^2*Real.exp (-2*η*t) +
      M^2*∫ s in 0..t, Real.exp (-2*η*(t-s))*ρ s*m s := by
  let k (s : ℝ) := M^2*Real.exp (-2*η*(t-s))
  have hg : IntervalIntegrable (fun s => k s*(ρ s*m s)) volume 0 t :=
    (hlocal t ht).continuousOn_mul (show Continuous k by dsimp [k];fun_prop).continuousOn
  rw [hiso t ht]
  apply add_le_add (hz t ht)
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_of_le ht]
  have hgoal : (fun s => M^2*(Real.exp (-2*η*(t-s))*ρ s*m s)) = (fun s => k s*(ρ s*m s)) := by
    funext s; dsimp [k]; ring
  rw [hgoal]
  refine integral_mono_of_nonneg ?_ hg.1 ?_
  · filter_upwards with s
    apply integral_nonneg
    intro ω; unfold propagatedEnergy; positivity
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hleft] with s hlefts hs
    have hR' := hR (t-s) (sub_nonneg.mpr hs.2)
    have heq : (M*Real.exp (-η*(t-s)))^2 = k s := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; unfold k; congr 2; ring
    rw [← hlefts hs.1.le, ← mul_assoc, ← integral_const_mul]
    refine integral_mono_of_nonneg ?_ ((hX s).const_mul _) ?_
    · filter_upwards with ω; unfold propagatedEnergy; positivity
    · filter_upwards with ω
      simpa only [heq] using propagated_energy_le ν (R (t-s)) (C s) (G s)
        (X s ω) hR' (hj s _) (hpow s _)

/-- End-to-end deterministic/probabilistic reduction: the gap guarantees a single
choice of constants working for every history and every moment with the stated
variation-of-constants energy identity. Independence and orthogonality are
the stochastic ingredients entering that identity. -/
theorem averaged_power_from_energy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Measure U) (R : ℝ → E →L[ℝ] E) (C : ℝ → J → E →L[ℝ] E)
    (G : ℝ → U → E →L[ℝ] E) (ρ : ℝ → ℝ) {M η D : ℝ}
    (hM : 1 ≤ M) (hρ : ∀ t, 0 ≤ t → 0 ≤ ρ t)
    (hi : ∀ T, 0 ≤ T → IntervalIntegrable ρ volume 0 T)
    (hfinite : atTop.IsBoundedUnder (· ≤ ·) (fun t : ℝ => (∫ s in 0..t, ρ s)/t))
    (hgap : M^2 * limsup (fun t : ℝ => (∫ s in 0..t, ρ s)/t) atTop < 2*η)
    (hR : ∀ t, 0 ≤ t → ‖R t‖ ≤ M*Real.exp (-η*t))
    (hj : ∀ s v, Integrable (fun u => ‖G s u v‖^2) ν)
    (hpow : ∀ s v, noiseEnergy ν (C s) (G s) v ≤ ρ s * ‖v‖^2) :
    ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧ ∀ (H : ℝ) (X : ℝ → Ω → E) (m z₂ : ℝ → ℝ),
      (∀ s, Integrable (fun ω => ‖X s ω‖^2) P) →
      (∀ᵐ s ∂volume, 0 ≤ s → ∫ ω, ‖X s ω‖^2 ∂P = m s) →
      (∀ t, 0 ≤ t → IntervalIntegrable (fun s => ρ s*m s) volume 0 t) →
      (∀ t, 0 ≤ t → z₂ t ≤ D^2*H^2*Real.exp (-2*η*t)) →
      (∀ t, 0 ≤ t → m t = z₂ t +
        ∫ s in 0..t, ∫ ω, propagatedEnergy ν (R (t-s)) (C s) (G s) (X s ω) ∂P) →
      ∀ t, 0 ≤ t → m t ≤ K*H^2*Real.exp (-γ*t) := by
  obtain ⟨K,γ,hK,hγ,h⟩ := averaged_power_criterion (D := D) hM hρ hi hfinite hgap
  exact ⟨K,γ,hK,hγ,fun H X m z₂ hX hl hlocal hz hiso =>
    h m H hlocal (moment_inequality_of_isometry P ν R C G X m z₂ ρ hR hj hpow hX hl hlocal hz hiso)⟩

end
end PHYS20911.Section2

end

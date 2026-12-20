/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.CostMassBound

@[expose] public section

/-! Sharpened upper bound `costMass < 4614 / 1000` combining:
    1. `gamma_le_shifted 40` (`81/2 = 3^4 / 2`) yielding `sieveA < 35624 / 10000`;
    2. Closed-form degree-5 Taylor lower bound for `dfun` on `[2, 4]`;
    3. Six-step antitone Buchstab lower bound for `oddCost` on `[3, 5]` at `{2,3,5}`-smooth
       shifted nodes `3, 13/4, 7/2, 11/3, 34/9, 4, 5` (requiring only `log 2`, `log 3`, `log 5`). -/
namespace LogGain.SharpCostBound
set_option linter.unusedSimpArgs false
open Set MeasureTheory
open OAI.Erdos970
open NumberTheoryLean NumberTheoryLean.LinearSieveFunctions NumberTheoryLean.BuchstabBridge
open NumberTheoryLean.DerivativeWeights NumberTheoryLean.FinitePathGeometry
open NumberTheoryLean.NormalizedDeficits
open Erdos970Dependency.InvariantDensities Erdos970Dependency.DeficitIntegralValues
open Erdos970Dependency.InvariantCostBound
open LogGain.CostBound

/-! ### 1. Tight `sieveA` bound via `n = 40` (`40 + 1/2 = 81/2 = 3^4 / 2`) -/

theorem exp_gamma_lt_sharp : Real.exp Real.eulerMascheroniConstant < 17812 / 10000 := by
  have hg := LogGain.EulerBound.gamma_le_shifted 40
  unfold LogGain.EulerBound.shifted at hg
  have h40 : (harmonic 40 : ℝ) = 2078178381193813 / 485721041551200 := by
    simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h40_arg : ((40:ℕ):ℝ) + 1/2 = (81:ℝ)/2 := by norm_num
  rw [h40, h40_arg] at hg
  have h81_2 : Real.log ((81:ℝ)/2) = 4 * Real.log 3 - Real.log 2 := by
    rw [show (81:ℝ)/2 = (3:ℝ)^4 / 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have h72 : Real.log 72 = 3 * Real.log 2 + 2 * Real.log 3 := by
    rw [show (72:ℝ) = (2:ℝ)^3 * (3:ℝ)^2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  have hsplit : Real.log (17812/10000 : ℝ) + Real.log ((81:ℝ)/2) =
      Real.log 72 + Real.log (40077/40000 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hsmall : 1 - (40077/40000 : ℝ)⁻¹ ≤ Real.log (40077/40000 : ℝ) :=
    Real.one_sub_inv_le_log_of_pos (by norm_num)
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3l := Real.log_three_gt_d9
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 17812/10000)).mp
  norm_num at hsmall h2l h2u h3l
  linarith

theorem sieveA_lt_sharp : sieveA < 35624 / 10000 := by
  unfold sieveA
  linarith [exp_gamma_lt_sharp]

/-! ### 2. Polynomial Taylor bounds for `log (1 + u)` and `log u` -/

theorem log_one_add_le_poly5 {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u - u^2/2 + u^3/3 - u^4/4 + u^5/5 := by
  let g : ℝ → ℝ := fun t => t - t^2/2 + t^3/3 - t^4/4 + t^5/5 - Real.log (1 + t)
  have hd : ∀ t > (0:ℝ), HasDerivAt g (t^5 / (1 + t)) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith
    have h1 := hasDerivAt_id t
    have h2 := (hasDerivAt_pow 2 t).div_const 2
    have h3 := (hasDerivAt_pow 3 t).div_const 3
    have h4 := (hasDerivAt_pow 4 t).div_const 4
    have h5 := (hasDerivAt_pow 5 t).div_const 5
    have hl := ((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id t)).log ht1
    refine (((((h1.sub h2).add h3).sub h4).add h5).sub hl).congr_deriv ?_
    simp only [Pi.add_apply, id_eq]
    field_simp
    ring
  have hcont : ContinuousOn g (Ici 0) := by
    intro t ht
    change 0 ≤ t at ht
    have ht1 : 1 + t ≠ 0 := by linarith
    apply ContinuousAt.continuousWithinAt
    unfold g
    fun_prop (disch := assumption)
  have hmono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
    · intro t ht
      rw [interior_Ici] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hd t ht).deriv]
      change 0 < t at ht
      positivity
  have h0 : g 0 ≤ g u := hmono self_mem_Ici hu hu
  simp only [g, add_zero, Real.log_one] at h0
  norm_num at h0
  linarith

theorem log_one_add_le_poly3 {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u - u^2/2 + u^3/3 := by
  let g : ℝ → ℝ := fun t => t - t^2/2 + t^3/3 - Real.log (1 + t)
  have hd : ∀ t > (0:ℝ), HasDerivAt g (t^3 / (1 + t)) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith
    have h1 := hasDerivAt_id t
    have h2 := (hasDerivAt_pow 2 t).div_const 2
    have h3 := (hasDerivAt_pow 3 t).div_const 3
    have hl := ((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id t)).log ht1
    refine (((h1.sub h2).add h3).sub hl).congr_deriv ?_
    simp only [Pi.add_apply, id_eq]
    field_simp
    ring
  have hcont : ContinuousOn g (Ici 0) := by
    intro t ht
    change 0 ≤ t at ht
    have ht1 : 1 + t ≠ 0 := by linarith
    apply ContinuousAt.continuousWithinAt
    unfold g
    fun_prop (disch := assumption)
  have hmono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
    · intro t ht
      rw [interior_Ici] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hd t ht).deriv]
      change 0 < t at ht
      positivity
  have h0 : g 0 ≤ g u := hmono self_mem_Ici hu hu
  simp only [g, add_zero, Real.log_one] at h0
  norm_num at h0
  linarith

theorem log_ge_pade1 {u : ℝ} (hu : 1 ≤ u) :
    2 * (u - 1) / (u + 1) ≤ Real.log u := by
  let g : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hd : ∀ t > (1:ℝ), HasDerivAt g ((t - 1)^2 / (t * (t + 1)^2)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have ht1 : t + 1 ≠ 0 := by linarith
    have hl := Real.hasDerivAt_log ht0
    have hnum := ((hasDerivAt_id t).sub_const 1).const_mul 2
    have hden := (hasDerivAt_id t).add_const 1
    refine (hl.sub (hnum.div hden ht1)).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have hcont : ContinuousOn g (Ici 1) := by
    intro t ht
    change 1 ≤ t at ht
    have ht0 : t ≠ 0 := by linarith
    have ht1 : t + 1 ≠ 0 := by linarith
    apply ContinuousAt.continuousWithinAt
    unfold g
    fun_prop (disch := assumption)
  have hmono : MonotoneOn g (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont
    · intro t ht
      rw [interior_Ici] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hd t ht).deriv]
      change 1 < t at ht
      positivity
  have h0 : g 1 ≤ g u := hmono self_mem_Ici hu hu
  simp only [g, Real.log_one] at h0
  norm_num at h0
  linarith

/-! ### 3. Closed-form even saving on `[2, 4]` -/

noncomputable def d1Poly (s : ℝ) : ℝ := 1/(2*s^2) - 1/(3*s^3) + 1/(4*s^4) - 1/(5*s^5)

theorem d1Poly_le_dfun {s : ℝ} (hs : 0 < s) : d1Poly s ≤ dfun s := by
  have h := log_one_add_le_poly5 (show 0 ≤ 1/s by positivity)
  unfold d1Poly dfun cost
  have heq : (1/s) - (1/s)^2/2 + (1/s)^3/3 - (1/s)^4/4 + (1/s)^5/5 =
      1/s - (1/(2*s^2) - 1/(3*s^3) + 1/(4*s^4) - 1/(5*s^5)) := by ring
  linarith

noncomputable def evenPolyPrim (s : ℝ) : ℝ :=
  Real.log (s - 1) * (1/(2*s) - 1/(6*s^2) + 1/(12*s^3) - 1/(20*s^4) - 3/20)
    + (3:ℝ)/20 * Real.log s - 3/(20*s) + 1/(120*s^2) - 1/(20*s^3)

set_option maxHeartbeats 4000000 in
theorem evenPolyPrim_deriv {s : ℝ} (hs : 1 < s) :
    HasDerivAt evenPolyPrim ((s/(s - 1) - Real.log (s - 1)) * d1Poly s) s := by
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s - 1 ≠ 0 := by linarith
  have hl1 := ((hasDerivAt_id s).sub_const 1).log hs1
  have hr1 := (hasDerivAt_const s (1:ℝ)).div ((hasDerivAt_const s (2:ℝ)).mul (hasDerivAt_id s)) (mul_ne_zero (by norm_num) hs0)
  have hr2 := (hasDerivAt_const s (1:ℝ)).div ((hasDerivAt_const s (6:ℝ)).mul (hasDerivAt_pow 2 s)) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs0))
  have hr3 := (hasDerivAt_const s (1:ℝ)).div ((hasDerivAt_const s (12:ℝ)).mul (hasDerivAt_pow 3 s)) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hs0))
  have hr4 := (hasDerivAt_const s (1:ℝ)).div ((hasDerivAt_const s (20:ℝ)).mul (hasDerivAt_pow 4 s)) (mul_ne_zero (by norm_num) (pow_ne_zero 4 hs0))
  have hr := (((hr1.sub hr2).add hr3).sub hr4).sub_const ((3:ℝ)/20)
  have hA := hl1.mul hr
  have hB := (hasDerivAt_const s ((3:ℝ)/20)).mul (Real.hasDerivAt_log hs0)
  have hB1 := (hasDerivAt_const s (3:ℝ)).div ((hasDerivAt_const s (20:ℝ)).mul (hasDerivAt_id s)) (mul_ne_zero (by norm_num) hs0)
  have hC := (hasDerivAt_const s (1:ℝ)).div ((hasDerivAt_const s (120:ℝ)).mul (hasDerivAt_pow 2 s)) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs0))
  have hD := (hasDerivAt_const s (1:ℝ)).div ((hasDerivAt_const s (20:ℝ)).mul (hasDerivAt_pow 3 s)) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hs0))
  have hd := (((hA.add hB).sub hB1).add hC).sub hD
  convert hd.congr_deriv ?_ using 1
  · funext x
    unfold evenPolyPrim
    simp only [id_eq, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
  · unfold d1Poly
    simp only [id_eq, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
    field_simp
    ring

noncomputable def evenSaveSharp : ℝ → ℝ :=
  (Icc (2:ℝ) 4).indicator (fun s => evenInitial s * d1Poly s)

theorem evenCost_le_sub_sharp (s : ℝ) : evenCost s ≤ evenMajor s - evenSaveSharp s := by
  by_cases hs : s ∈ Icc (2:ℝ) 4
  · have hs2 : (2:ℝ) ≤ s := hs.1
    have hs0 : 0 < s := by linarith
    have hphi := phiEven_eq_deficits hs2
    have hpos := phiEven_pos (by linarith : (1:ℝ) < s)
    have hexp := phiEven_explicit (by linarith : (1:ℝ) < s) hs.2
    have hmaj : lowerDeficit s + upperDeficit (s - 1) = phiEven s / s := by
      rw [eq_div_iff hs0.ne']
      linarith
    have hbase : evenMajor s - evenCost s = phiEven s * dfun s := by
      rw [evenCost, evenDensity, evenMajor, indicator_of_mem (show s ∈ Ici (2:ℝ) from hs2),
        indicator_of_mem (show s ∈ Ici (2:ℝ) from hs2)]
      try dsimp only
      rw [hmaj, dfun]
      ring
    rw [evenSaveSharp, indicator_of_mem hs, ← hexp]
    have hle := mul_le_mul_of_nonneg_left (d1Poly_le_dfun hs0) hpos.le
    linarith
  · rw [evenSaveSharp, indicator_of_notMem hs, sub_zero]
    exact evenCost_le_major s

theorem evenSaveSharp_integrable : Integrable evenSaveSharp := by
  unfold evenSaveSharp
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  intro s hs
  have hs0 : s ≠ 0 := by linarith [hs.1]
  have hs1 : s - 1 ≠ 0 := by linarith [hs.1]
  apply ContinuousAt.continuousWithinAt
  unfold evenInitial d1Poly
  fun_prop (disch := simp_all)

theorem evenSaveSharp_integral :
    (∫ s, evenSaveSharp s) = sieveA * (evenPolyPrim 4 - evenPolyPrim 2) := by
  unfold evenSaveSharp
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (2:ℝ) ≤ 4)]
  have heq : (∫ s in (2:ℝ)..4, evenInitial s * d1Poly s) =
      sieveA * ∫ s in (2:ℝ)..4, (s/(s - 1) - Real.log (s - 1)) * d1Poly s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    unfold evenInitial
    ring
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := evenPolyPrim)]
  · intro s hs
    rw [uIcc_of_le (by norm_num : (2:ℝ) ≤ 4)] at hs
    exact evenPolyPrim_deriv (by linarith [hs.1])
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (2:ℝ) ≤ 4)]
    intro s hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have hs1 : s - 1 ≠ 0 := by linarith [hs.1]
    apply ContinuousAt.continuousWithinAt
    unfold d1Poly
    fun_prop (disch := simp_all)

theorem even_cost_le_sharp :
    (∫ s, evenCost s) ≤ sieveA - 1 - sieveA * (evenPolyPrim 4 - evenPolyPrim 2) := by
  have hm : Integrable (fun s => evenMajor s - evenSaveSharp s) :=
    evenMajor_integrable.sub evenSaveSharp_integrable
  have h := integral_mono evenCost_integrable hm evenCost_le_sub_sharp
  rw [integral_sub evenMajor_integrable evenSaveSharp_integrable, evenSaveSharp_integral,
    evenMajor, integral_indicator measurableSet_Ici, even_majorant_integral.2] at h
  exact h

/-! ### 4. Six-step Buchstab odd saving on `[3, 5]` -/

noncomputable def phiOddLo (s : ℝ) : ℝ :=
  -1 - 2 * Real.log 2 + 4 / (s - 1) + 2 * Real.log (s - 1) - (s / (s - 1)) * Real.log (s - 2)

theorem inner_pade_prim_deriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => 2 * Real.log (x - 1) + 4 / (x - 1))
      (2 * (t - 3) / (t - 1)^2) t := by
  have ht1 : t - 1 ≠ 0 := by linarith
  have hl := (((hasDerivAt_id t).sub_const 1).log ht1).const_mul 2
  have hr := (hasDerivAt_const t (4:ℝ)).div ((hasDerivAt_id t).sub_const 1) ht1
  refine (hl.add hr).congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring

theorem phiOdd_ge_lo {s : ℝ} (hs3 : 3 ≤ s) (hs5 : s ≤ 5) :
    sieveA * phiOddLo s ≤ phiOdd s := by
  have hs1 : 1 ≤ s := by linarith
  rw [phiOdd_eq_deficits hs1]
  unfold upperDeficit lowerDeficit
  have hrew : s * (F sieveA s - 1 + (1 - f sieveA (s - 1))) = s * F sieveA s - s * f sieveA (s - 1) := by ring
  rw [hrew, mass_F_integral sieveA hs3, f_first_formula sieveA (s := s - 1) (by linarith) (by linarith)]
  have hint_lo : sieveA * (2 * Real.log (s - 1) + 4 / (s - 1) - 2 * Real.log 2 - 2) ≤
      ∫ t in (3:ℝ)..s, f sieveA (t - 1) := by
    have hprim : (∫ t in (3:ℝ)..s, sieveA * (2 * (t - 3) / (t - 1)^2)) =
        sieveA * (2 * Real.log (s - 1) + 4 / (s - 1) - 2 * Real.log 2 - 2) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => 2 * Real.log (x - 1) + 4 / (x - 1))]
      · rw [show (3:ℝ) - 1 = 2 by norm_num, show (4:ℝ) / 2 = 2 by norm_num]
        ring
      · intro t ht
        rw [uIcc_of_le hs3] at ht
        exact inner_pade_prim_deriv (by linarith [ht.1])
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hs3]
        intro t ht
        have ht1 : t - 1 ≠ 0 := by linarith [ht.1]
        apply ContinuousAt.continuousWithinAt
        fun_prop (disch := simp_all)
    rw [← hprim]
    apply intervalIntegral.integral_mono_on hs3
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hs3]
      intro t ht
      have ht1 : t - 1 ≠ 0 := by linarith [ht.1]
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := simp_all)
    · exact ((f_continuous sieveA).comp (continuous_id.sub continuous_const)).intervalIntegrable 3 s
    · intro t ht
      rw [f_first_formula sieveA (s := t - 1) (by linarith [ht.1]) (by linarith [ht.2])]
      have hp := log_ge_pade1 (u := t - 2) (by linarith [ht.1])
      have ht1pos : 0 < t - 1 := by linarith [ht.1]
      have ht1ne : t - 1 ≠ 0 := ht1pos.ne'
      have ht21 : t - 2 + 1 ≠ 0 := by linarith [ht.1]
      have hdiv := div_le_div_of_nonneg_right hp ht1pos.le
      have hmul := mul_le_mul_of_nonneg_left hdiv sieveA_pos.le
      have heq1 : sieveA * (2 * (t - 2 - 1) / (t - 2 + 1) / (t - 1)) =
          sieveA * (2 * (t - 3) / (t - 1)^2) := by
        field_simp
        ring
      have heq2 : sieveA * (Real.log (t - 2) / (t - 1)) =
          sieveA * Real.log (t - 1 - 1) / (t - 1) := by
        rw [show t - 1 - 1 = t - 2 by ring]
        ring
      linarith
  unfold phiOddLo
  have hs1ne : s - 1 ≠ 0 := by linarith
  rw [show s - 1 - 1 = s - 2 by ring]
  have hsub : s * (sieveA * Real.log (s - 2) / (s - 1)) = sieveA * ((s / (s - 1)) * Real.log (s - 2)) := by
    field_simp
  rw [hsub]
  linarith

noncomputable def d2Poly (s : ℝ) : ℝ := 1/(2*s^2) + 2/(3*s^3) - 1/(2*s^4) + 1/(3*s^5)

theorem d2Poly_pos {s : ℝ} (hs : 1 ≤ s) : 0 < d2Poly s := by
  unfold d2Poly
  have hs0 : 0 < s := by linarith
  have h : 1/(2*s^2) - 1/(2*s^4) ≥ 0 := by
    have hs2 : 1 ≤ s^2 := by nlinarith
    have hle : 2*s^2 ≤ 2*s^4 := by nlinarith [sq_nonneg s]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) hle)
  have h2 : 0 < 2/(3*s^3) + 1/(3*s^5) := by positivity
  linarith

theorem d2Poly_le_oddGap {s : ℝ} (hs : 1 ≤ s) :
    d2Poly s ≤ 1/s - oddFactor s * cost s := by
  have hs0 : 0 < s := by linarith
  have hc := log_one_add_le_poly3 (show 0 ≤ 1/s by positivity)
  change cost s ≤ (1/s) - (1/s)^2/2 + (1/s)^3/3 at hc
  have hof := (oddFactor_bounds hs).1
  have hmul := mul_le_mul_of_nonneg_left hc hof
  unfold oddFactor at hmul
  unfold d2Poly oddFactor
  have hid : 1/s - (1 - 1/s^2) * ((1/s) - (1/s)^2/2 + (1/s)^3/3) =
      1/(2*s^2) + 2/(3*s^3) - 1/(2*s^4) + 1/(3*s^5) := by
    field_simp
    ring
  linarith

noncomputable def d2PolyPrim (s : ℝ) : ℝ := (-1)/(2*s) - 1/(3*s^2) + 1/(6*s^3) - 1/(12*s^4)

theorem d2PolyPrim_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt d2PolyPrim (d2Poly s) s := by
  have hs0 : s ≠ 0 := hs.ne'
  have h1 := (hasDerivAt_const s (-1:ℝ)).div ((hasDerivAt_const s (2:ℝ)).mul (hasDerivAt_id s)) (mul_ne_zero (by norm_num) hs0)
  have h2 := (hasDerivAt_const s (1:ℝ)).div ((hasDerivAt_const s (3:ℝ)).mul (hasDerivAt_pow 2 s)) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs0))
  have h3 := (hasDerivAt_const s (1:ℝ)).div ((hasDerivAt_const s (6:ℝ)).mul (hasDerivAt_pow 3 s)) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hs0))
  have h4 := (hasDerivAt_const s (1:ℝ)).div ((hasDerivAt_const s (12:ℝ)).mul (hasDerivAt_pow 4 s)) (mul_ne_zero (by norm_num) (pow_ne_zero 4 hs0))
  have hd := ((h1.sub h2).add h3).sub h4
  convert hd.congr_deriv ?_ using 1
  · funext x
    unfold d2PolyPrim
    simp only [id_eq, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
  · unfold d2Poly
    simp only [id_eq, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
    field_simp
    ring

theorem d2Poly_integral {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (∫ s in u..v, d2Poly s) = d2PolyPrim v - d2PolyPrim u := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := d2PolyPrim)]
  · intro s hs
    rw [uIcc_of_le huv] at hs
    exact d2PolyPrim_deriv (by linarith [hs.1])
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le huv]
    intro s hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    apply ContinuousAt.continuousWithinAt
    unfold d2Poly
    fun_prop (disch := simp_all)

noncomputable def oddSlice (u v : ℝ) : ℝ → ℝ :=
  (Ioc u v).indicator (fun s => sieveA * phiOddLo v * d2Poly s)

noncomputable def oddStep35 : ℝ → ℝ :=
  oddSlice 3 (13/4) + oddSlice (13/4) (7/2) + oddSlice (7/2) (11/3)
    + oddSlice (11/3) (34/9) + oddSlice (34/9) 4 + oddSlice 4 5

private theorem odd_slice_bound {u v s : ℝ} (_hu3 : 3 ≤ u) (hv5 : v ≤ 5) (hs : s ∈ Ioc u v) :
    sieveA * phiOddLo v * d2Poly s ≤ oddMajor s - oddCost s := by
  have hs1 : 1 ≤ s := by linarith [hs.1]
  have hs0 : 0 < s := by linarith
  have hphi := phiOdd_eq_deficits hs1
  have hmaj : upperDeficit s + lowerDeficit (s - 1) = phiOdd s / s := by
    rw [eq_div_iff hs0.ne']
    linarith
  have hgap : oddMajor s - oddCost s = phiOdd s * (1/s - oddFactor s * cost s) := by
    rw [oddCost, oddDensity, oddMajor, indicator_of_mem (show s ∈ Ici (1:ℝ) from hs1),
      indicator_of_mem (show s ∈ Ici (1:ℝ) from hs1)]
    try dsimp only
    rw [hmaj]
    ring
  rw [hgap]
  have h1 : sieveA * phiOddLo v ≤ phiOdd s :=
    (phiOdd_ge_lo (by linarith [hs.1, hs.2]) hv5).trans (phiOdd_antitone hs.2)
  have h2 := mul_le_mul_of_nonneg_right h1 (d2Poly_pos hs1).le
  have h3 := mul_le_mul_of_nonneg_left (d2Poly_le_oddGap hs1) (phiOdd_pos s).le
  linarith

private theorem oddSlice_zero {u v s : ℝ} (h : s ∉ Ioc u v) : oddSlice u v s = 0 := by
  unfold oddSlice Set.indicator
  exact if_neg h

private theorem oddSlice_mem {u v s : ℝ} (h : s ∈ Ioc u v) :
    oddSlice u v s = sieveA * phiOddLo v * d2Poly s := by
  unfold oddSlice Set.indicator
  exact if_pos h

noncomputable def oddSaveTotal : ℝ → ℝ := oddSave + oddStep35

theorem oddCost_le_sub_sharp (s : ℝ) : oddCost s ≤ oddMajor s - oddSaveTotal s := by
  change oddCost s ≤ oddMajor s - (oddSave s + oddStep35 s)
  by_cases h13 : s ∈ Icc (1:ℝ) 3
  · have hz : oddStep35 s = 0 := by
      change oddSlice 3 (13/4) s + oddSlice (13/4) (7/2) s + oddSlice (7/2) (11/3) s
        + oddSlice (11/3) (34/9) s + oddSlice (34/9) 4 s + oddSlice 4 5 s = 0
      rw [oddSlice_zero (by intro h; linarith [h.1, h13.2]),
        oddSlice_zero (by intro h; linarith [h.1, h13.2]),
        oddSlice_zero (by intro h; linarith [h.1, h13.2]),
        oddSlice_zero (by intro h; linarith [h.1, h13.2]),
        oddSlice_zero (by intro h; linarith [h.1, h13.2]),
        oddSlice_zero (by intro h; linarith [h.1, h13.2])]
      ring
    rw [hz, add_zero]
    exact oddCost_le_sub s
  · have hz0 : oddSave s = 0 := by
      unfold oddSave Set.indicator
      exact if_neg h13
    rw [hz0, zero_add]
    change oddCost s ≤ oddMajor s - (oddSlice 3 (13/4) s + oddSlice (13/4) (7/2) s
      + oddSlice (7/2) (11/3) s + oddSlice (11/3) (34/9) s + oddSlice (34/9) 4 s + oddSlice 4 5 s)
    by_cases ha : s ∈ Ioc (3:ℝ) (13/4)
    · rw [oddSlice_mem ha,
        oddSlice_zero (by intro h; linarith [h.1, ha.2]),
        oddSlice_zero (by intro h; linarith [h.1, ha.2]),
        oddSlice_zero (by intro h; linarith [h.1, ha.2]),
        oddSlice_zero (by intro h; linarith [h.1, ha.2]),
        oddSlice_zero (by intro h; linarith [h.1, ha.2])]
      linarith [odd_slice_bound (by norm_num) (by norm_num) ha]
    · rw [oddSlice_zero ha, zero_add]
      by_cases hb : s ∈ Ioc (13/4:ℝ) (7/2)
      · rw [oddSlice_mem hb,
          oddSlice_zero (by intro h; linarith [h.1, hb.2]),
          oddSlice_zero (by intro h; linarith [h.1, hb.2]),
          oddSlice_zero (by intro h; linarith [h.1, hb.2]),
          oddSlice_zero (by intro h; linarith [h.1, hb.2])]
        linarith [odd_slice_bound (by norm_num) (by norm_num) hb]
      · rw [oddSlice_zero hb, zero_add]
        by_cases hc : s ∈ Ioc (7/2:ℝ) (11/3)
        · rw [oddSlice_mem hc,
            oddSlice_zero (by intro h; linarith [h.1, hc.2]),
            oddSlice_zero (by intro h; linarith [h.1, hc.2]),
            oddSlice_zero (by intro h; linarith [h.1, hc.2])]
          linarith [odd_slice_bound (by norm_num) (by norm_num) hc]
        · rw [oddSlice_zero hc, zero_add]
          by_cases hd : s ∈ Ioc (11/3:ℝ) (34/9)
          · rw [oddSlice_mem hd,
              oddSlice_zero (by intro h; linarith [h.1, hd.2]),
              oddSlice_zero (by intro h; linarith [h.1, hd.2])]
            linarith [odd_slice_bound (by norm_num) (by norm_num) hd]
          · rw [oddSlice_zero hd, zero_add]
            by_cases he : s ∈ Ioc (34/9:ℝ) 4
            · rw [oddSlice_mem he,
                oddSlice_zero (by intro h; linarith [h.1, he.2])]
              linarith [odd_slice_bound (by norm_num) (by norm_num) he]
            · rw [oddSlice_zero he, zero_add]
              by_cases hf : s ∈ Ioc (4:ℝ) 5
              · rw [oddSlice_mem hf]
                linarith [odd_slice_bound (by norm_num) (by norm_num) hf]
              · rw [oddSlice_zero hf, sub_zero]
                exact oddCost_le_major s

private theorem oddSlice_integrable (u v : ℝ) (hu : 0 < u) :
    Integrable (oddSlice u v) := by
  unfold oddSlice
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  apply (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Ioc_subset_Icc_self
  intro s hs
  have hs0 : s ≠ 0 := by linarith [hs.1]
  apply ContinuousAt.continuousWithinAt
  unfold d2Poly
  fun_prop (disch := simp_all)

private theorem oddSlice_integral (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) :
    (∫ s, oddSlice u v s) = (sieveA * phiOddLo v) * (d2PolyPrim v - d2PolyPrim u) := by
  unfold oddSlice
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_const_mul, d2Poly_integral hu huv]

theorem oddStep35_integrable : Integrable oddStep35 := by
  unfold oddStep35
  exact (((((oddSlice_integrable 3 (13/4) (by norm_num)).add
    (oddSlice_integrable (13/4) (7/2) (by norm_num))).add
    (oddSlice_integrable (7/2) (11/3) (by norm_num))).add
    (oddSlice_integrable (11/3) (34/9) (by norm_num))).add
    (oddSlice_integrable (34/9) 4 (by norm_num))).add
    (oddSlice_integrable 4 5 (by norm_num))

noncomputable def K_o_35 : ℝ :=
  phiOddLo (13/4) * (d2PolyPrim (13/4) - d2PolyPrim 3)
  + phiOddLo (7/2) * (d2PolyPrim (7/2) - d2PolyPrim (13/4))
  + phiOddLo (11/3) * (d2PolyPrim (11/3) - d2PolyPrim (7/2))
  + phiOddLo (34/9) * (d2PolyPrim (34/9) - d2PolyPrim (11/3))
  + phiOddLo 4 * (d2PolyPrim 4 - d2PolyPrim (34/9))
  + phiOddLo 5 * (d2PolyPrim 5 - d2PolyPrim 4)

theorem oddStep35_integral : (∫ s, oddStep35 s) = sieveA * K_o_35 := by
  have i1 := oddSlice_integrable 3 (13/4) (by norm_num)
  have i2 := oddSlice_integrable (13/4) (7/2) (by norm_num)
  have i3 := oddSlice_integrable (7/2) (11/3) (by norm_num)
  have i4 := oddSlice_integrable (11/3) (34/9) (by norm_num)
  have i5 := oddSlice_integrable (34/9) 4 (by norm_num)
  have i6 := oddSlice_integrable 4 5 (by norm_num)
  unfold oddStep35
  change (∫ s, ((((oddSlice 3 (13/4) + oddSlice (13/4) (7/2) + oddSlice (7/2) (11/3)
    + oddSlice (11/3) (34/9) + oddSlice (34/9) 4) s) + oddSlice 4 5 s))) = _
  rw [integral_add ((((i1.add i2).add i3).add i4).add i5) i6]
  change (∫ s, (((oddSlice 3 (13/4) + oddSlice (13/4) (7/2) + oddSlice (7/2) (11/3)
    + oddSlice (11/3) (34/9)) s) + oddSlice (34/9) 4 s)) + _ = _
  rw [integral_add (((i1.add i2).add i3).add i4) i5]
  change ((∫ s, ((oddSlice 3 (13/4) + oddSlice (13/4) (7/2) + oddSlice (7/2) (11/3)) s
    + oddSlice (11/3) (34/9) s)) + _) + _ = _
  rw [integral_add ((i1.add i2).add i3) i4]
  change (((∫ s, ((oddSlice 3 (13/4) + oddSlice (13/4) (7/2)) s + oddSlice (7/2) (11/3) s))
    + _) + _) + _ = _
  rw [integral_add (i1.add i2) i3]
  change ((((∫ s, (oddSlice 3 (13/4) s + oddSlice (13/4) (7/2) s)) + _) + _) + _) + _ = _
  rw [integral_add i1 i2,
    oddSlice_integral 3 (13/4) (by norm_num) (by norm_num),
    oddSlice_integral (13/4) (7/2) (by norm_num) (by norm_num),
    oddSlice_integral (7/2) (11/3) (by norm_num) (by norm_num),
    oddSlice_integral (11/3) (34/9) (by norm_num) (by norm_num),
    oddSlice_integral (34/9) 4 (by norm_num) (by norm_num),
    oddSlice_integral 4 5 (by norm_num) (by norm_num)]
  unfold K_o_35
  ring

theorem odd_cost_le_sharp :
    (∫ s, oddCost s) ≤ sieveA + 1 - sieveA * (((16:ℝ)/3*Real.log 3 - (20:ℝ)/3*Real.log 2 - 2/3) + K_o_35) := by
  have hsave_int : Integrable oddSaveTotal := oddSave_integrable.add oddStep35_integrable
  have hm : Integrable (fun s => oddMajor s - oddSaveTotal s) := oddMajor_integrable.sub hsave_int
  have h := integral_mono oddCost_integrable hm oddCost_le_sub_sharp
  rw [integral_sub oddMajor_integrable hsave_int] at h
  have htot : (∫ s, oddSaveTotal s) = (∫ s, oddSave s) + (∫ s, oddStep35 s) := by
    change (∫ s, oddSave s + oddStep35 s) = _
    exact integral_add oddSave_integrable oddStep35_integrable
  rw [htot, oddSave_integral, oddStep35_integral,
    oddMajor, integral_indicator measurableSet_Ici, odd_majorant_integral.2] at h
  linarith

/-! ### 5. Explicit rational evaluation using only `log 2`, `log 3`, `log 5` -/

set_option maxHeartbeats 4000000 in
theorem costMass_lt_sharp : costMass < (4614:ℝ)/1000 := by
  have he := even_cost_le_sharp
  have ho := odd_cost_le_sharp
  have hc : costMass ≤ sieveA * (2 - ((16:ℝ)/3*Real.log 3 - (20:ℝ)/3*Real.log 2 - 2/3)
      - (evenPolyPrim 4 - evenPolyPrim 2) - K_o_35) := by
    unfold costMass
    linarith
  have hA := sieveA_lt_sharp
  have hA0 : 0 < sieveA := sieveA_pos
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = (2:ℝ)^2 by norm_num, Real.log_pow]; norm_num
  have hl9_4 : Real.log ((13:ℝ)/4 - 1) = 2 * Real.log 3 - 2 * Real.log 2 := by
    rw [show (13:ℝ)/4 - 1 = (3:ℝ)^2 / (2:ℝ)^2 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have hl5_4 : Real.log ((13:ℝ)/4 - 2) = Real.log 5 - 2 * Real.log 2 := by
    rw [show (13:ℝ)/4 - 2 = 5 / (2:ℝ)^2 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have hl5_2 : Real.log ((7:ℝ)/2 - 1) = Real.log 5 - Real.log 2 := by
    rw [show (7:ℝ)/2 - 1 = 5 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  have hl3_2 : Real.log ((7:ℝ)/2 - 2) = Real.log 3 - Real.log 2 := by
    rw [show (7:ℝ)/2 - 2 = 3 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  have hl8_3 : Real.log ((11:ℝ)/3 - 1) = 3 * Real.log 2 - Real.log 3 := by
    rw [show (11:ℝ)/3 - 1 = (2:ℝ)^3 / 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have hl5_3 : Real.log ((11:ℝ)/3 - 2) = Real.log 5 - Real.log 3 := by
    rw [show (11:ℝ)/3 - 2 = 5 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  have hl25_9 : Real.log ((34:ℝ)/9 - 1) = 2 * Real.log 5 - 2 * Real.log 3 := by
    rw [show (34:ℝ)/9 - 1 = (5:ℝ)^2 / (3:ℝ)^2 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have hl16_9 : Real.log ((34:ℝ)/9 - 2) = 4 * Real.log 2 - 2 * Real.log 3 := by
    rw [show (34:ℝ)/9 - 2 = (2:ℝ)^4 / (3:ℝ)^2 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have hl4_1 : Real.log ((4:ℝ) - 1) = Real.log 3 := by norm_num
  have hl4_2 : Real.log ((4:ℝ) - 2) = Real.log 2 := by norm_num
  have hl5_1 : Real.log ((5:ℝ) - 1) = 2 * Real.log 2 := by
    rw [show (5:ℝ) - 1 = (2:ℝ)^2 by norm_num, Real.log_pow]; norm_num
  have hl5_2b : Real.log ((5:ℝ) - 2) = Real.log 3 := by norm_num
  have hl2_1 : Real.log ((2:ℝ) - 1) = 0 := by norm_num
  unfold evenPolyPrim K_o_35 phiOddLo d2PolyPrim at hc
  rw [hl9_4, hl5_4, hl5_2, hl3_2, hl8_3, hl5_3, hl25_9, hl16_9,
    hl4_1, hl4_2, hl5_1, hl5_2b, hl2_1, hl4] at hc
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3l := Real.log_three_gt_d9
  have h3u := Real.log_three_lt_d9
  have h5l := Real.log_five_gt_d9
  have h5u := Real.log_five_lt_d9
  norm_num at h2l h2u h3l h3u h5l h5u
  have hbr : 2 - ((16:ℝ)/3*Real.log 3 - (20:ℝ)/3*Real.log 2 - 2/3)
      - ((Real.log 3 * (1/(2*4) - 1/(6*4^2) + 1/(12*4^3) - 1/(20*4^4) - 3/20)
          + (3:ℝ)/20 * (2 * Real.log 2) - 3/(20*4) + 1/(120*4^2) - 1/(20*4^3))
        - (0 * (1/(2*2) - 1/(6*2^2) + 1/(12*2^3) - 1/(20*2^4) - 3/20)
          + (3:ℝ)/20 * Real.log 2 - 3/(20*2) + 1/(120*2^2) - 1/(20*2^3)))
      - ((-1 - 2*Real.log 2 + 4/((13:ℝ)/4 - 1) + 2*(2*Real.log 3 - 2*Real.log 2)
            - ((13:ℝ)/4 / ((13:ℝ)/4 - 1))*(Real.log 5 - 2*Real.log 2))
          * (((-1)/(2*((13:ℝ)/4)) - 1/(3*((13:ℝ)/4)^2) + 1/(6*((13:ℝ)/4)^3) - 1/(12*((13:ℝ)/4)^4))
            - ((-1)/(2*3) - 1/(3*3^2) + 1/(6*3^3) - 1/(12*3^4)))
        + (-1 - 2*Real.log 2 + 4/((7:ℝ)/2 - 1) + 2*(Real.log 5 - Real.log 2)
            - ((7:ℝ)/2 / ((7:ℝ)/2 - 1))*(Real.log 3 - Real.log 2))
          * (((-1)/(2*((7:ℝ)/2)) - 1/(3*((7:ℝ)/2)^2) + 1/(6*((7:ℝ)/2)^3) - 1/(12*((7:ℝ)/2)^4))
            - ((-1)/(2*((13:ℝ)/4)) - 1/(3*((13:ℝ)/4)^2) + 1/(6*((13:ℝ)/4)^3) - 1/(12*((13:ℝ)/4)^4)))
        + (-1 - 2*Real.log 2 + 4/((11:ℝ)/3 - 1) + 2*(3*Real.log 2 - Real.log 3)
            - ((11:ℝ)/3 / ((11:ℝ)/3 - 1))*(Real.log 5 - Real.log 3))
          * (((-1)/(2*((11:ℝ)/3)) - 1/(3*((11:ℝ)/3)^2) + 1/(6*((11:ℝ)/3)^3) - 1/(12*((11:ℝ)/3)^4))
            - ((-1)/(2*((7:ℝ)/2)) - 1/(3*((7:ℝ)/2)^2) + 1/(6*((7:ℝ)/2)^3) - 1/(12*((7:ℝ)/2)^4)))
        + (-1 - 2*Real.log 2 + 4/((34:ℝ)/9 - 1) + 2*(2*Real.log 5 - 2*Real.log 3)
            - ((34:ℝ)/9 / ((34:ℝ)/9 - 1))*(4*Real.log 2 - 2*Real.log 3))
          * (((-1)/(2*((34:ℝ)/9)) - 1/(3*((34:ℝ)/9)^2) + 1/(6*((34:ℝ)/9)^3) - 1/(12*((34:ℝ)/9)^4))
            - ((-1)/(2*((11:ℝ)/3)) - 1/(3*((11:ℝ)/3)^2) + 1/(6*((11:ℝ)/3)^3) - 1/(12*((11:ℝ)/3)^4)))
        + (-1 - 2*Real.log 2 + 4/(4 - 1) + 2*Real.log 3 - (4 / (4 - 1))*Real.log 2)
          * (((-1)/(2*4) - 1/(3*4^2) + 1/(6*4^3) - 1/(12*4^4))
            - ((-1)/(2*((34:ℝ)/9)) - 1/(3*((34:ℝ)/9)^2) + 1/(6*((34:ℝ)/9)^3) - 1/(12*((34:ℝ)/9)^4)))
        + (-1 - 2*Real.log 2 + 4/(5 - 1) + 2*(2*Real.log 2) - (5 / (5 - 1))*Real.log 3)
          * (((-1)/(2*5) - 1/(3*5^2) + 1/(6*5^3) - 1/(12*5^4))
            - ((-1)/(2*4) - 1/(3*4^2) + 1/(6*4^3) - 1/(12*4^4)))) < 12951 / 10000 := by
    linarith
  calc costMass ≤ _ := hc
    _ ≤ sieveA * (12951 / 10000) := mul_le_mul_of_nonneg_left hbr.le hA0.le
    _ < (35624 / 10000) * (12951 / 10000) := mul_lt_mul_of_pos_right hA (by norm_num)
    _ < (4614:ℝ)/1000 := by norm_num

end LogGain.SharpCostBound

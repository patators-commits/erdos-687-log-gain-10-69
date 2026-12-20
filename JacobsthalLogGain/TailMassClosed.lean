/- SPDX-License-Identifier: Apache-2.0 -/
module

public import OAI.NumberTheory.Jacobsthal.Estimates.SourceRootReference

@[expose] public section

/-! Exact closed forms of `scalarTailMass 2 0 2` and `scalarTailMass 3 0 2` in `ℚ[log 2]`
    via the recurrence `scalarTailMass_succ`, checked at every step by differentiation. -/
namespace LogGain.TailMassClosed
set_option linter.unusedSimpArgs false
open MeasureTheory Set OAI.Erdos970 ErdosOmissionTail ErdosContinuousOmission

noncomputable def K0 (S a u c : ℝ) : ℝ :=
  (((S+a+u+2*c)^3-(S+2*a)^3)/12)/(a*u*c^2)

noncomputable def M1 (S a u : ℝ) : ℝ :=
  (((-1:ℝ)/3) * (a^1)⁻¹ * (u^1)⁻¹)
  + ((-1:ℝ) * (a^1)⁻¹)
  + (((5:ℝ)/4) * (a^1)⁻¹ * u^1)
  + (((1:ℝ)/2) * (a^1)⁻¹ * u^1 * (Real.log u)^1)
  + (((1:ℝ)/12) * (a^1)⁻¹ * u^2)
  + ((-1:ℝ) * (u^1)⁻¹)
  + (((3:ℝ)/4))
  + ((1:ℝ) * (Real.log u)^1)
  + (((1:ℝ)/4) * u^1)
  + (((-1:ℝ)/4) * a^1 * (u^1)⁻¹)
  + (((1:ℝ)/2) * a^1 * (u^1)⁻¹ * (Real.log u)^1)
  + (((1:ℝ)/4) * a^1)
  + (((7:ℝ)/12) * a^2 * (u^2)⁻¹)
  + (((-7:ℝ)/12) * a^2 * (u^1)⁻¹)
  + ((-1:ℝ) * S^1 * (a^1)⁻¹ * (u^1)⁻¹)
  + (((3:ℝ)/4) * S^1 * (a^1)⁻¹)
  + ((1:ℝ) * S^1 * (a^1)⁻¹ * (Real.log u)^1)
  + (((1:ℝ)/4) * S^1 * (a^1)⁻¹ * u^1)
  + (((-1:ℝ)/2) * S^1 * (u^1)⁻¹)
  + ((1:ℝ) * S^1 * (u^1)⁻¹ * (Real.log u)^1)
  + (((1:ℝ)/2) * S^1)
  + (((3:ℝ)/4) * S^1 * a^1 * (u^2)⁻¹)
  + (((-3:ℝ)/4) * S^1 * a^1 * (u^1)⁻¹)
  + (((-1:ℝ)/4) * S^2 * (a^1)⁻¹ * (u^1)⁻¹)
  + (((1:ℝ)/2) * S^2 * (a^1)⁻¹ * (u^1)⁻¹ * (Real.log u)^1)
  + (((1:ℝ)/4) * S^2 * (a^1)⁻¹)
  + (((1:ℝ)/4) * S^2 * (u^2)⁻¹)
  + (((-1:ℝ)/4) * S^2 * (u^1)⁻¹)

noncomputable def P1 (S a u c : ℝ) : ℝ :=
  (((1:ℝ)/3) * (a^1)⁻¹ * (u^1)⁻¹ * c^2)
  + ((1:ℝ) * (a^1)⁻¹ * c^1)
  + (((1:ℝ)/2) * (a^1)⁻¹ * u^1 * (Real.log c)^1)
  + (((-1:ℝ)/12) * (a^1)⁻¹ * u^2 * (c^1)⁻¹)
  + ((1:ℝ) * (u^1)⁻¹ * c^1)
  + ((1:ℝ) * (Real.log c)^1)
  + (((-1:ℝ)/4) * u^1 * (c^1)⁻¹)
  + (((1:ℝ)/2) * a^1 * (u^1)⁻¹ * (Real.log c)^1)
  + (((-1:ℝ)/4) * a^1 * (c^1)⁻¹)
  + (((7:ℝ)/12) * a^2 * (u^1)⁻¹ * (c^1)⁻¹)
  + ((1:ℝ) * S^1 * (a^1)⁻¹ * (u^1)⁻¹ * c^1)
  + ((1:ℝ) * S^1 * (a^1)⁻¹ * (Real.log c)^1)
  + (((-1:ℝ)/4) * S^1 * (a^1)⁻¹ * u^1 * (c^1)⁻¹)
  + ((1:ℝ) * S^1 * (u^1)⁻¹ * (Real.log c)^1)
  + (((-1:ℝ)/2) * S^1 * (c^1)⁻¹)
  + (((3:ℝ)/4) * S^1 * a^1 * (u^1)⁻¹ * (c^1)⁻¹)
  + (((1:ℝ)/2) * S^2 * (a^1)⁻¹ * (u^1)⁻¹ * (Real.log c)^1)
  + (((-1:ℝ)/4) * S^2 * (a^1)⁻¹ * (c^1)⁻¹)
  + (((1:ℝ)/4) * S^2 * (u^1)⁻¹ * (c^1)⁻¹)

set_option maxHeartbeats 4000000 in
theorem P1_deriv (S a u c : ℝ) (ha : 0 < a) (hu : 0 < u) (hc : 0 < c) :
    HasDerivAt (fun c : ℝ => P1 S a u c) (K0 S a u c) c := by
  unfold K0
  have h0 := ((hasDerivAt_const c (((1:ℝ)/3) * (a^1)⁻¹ * (u^1)⁻¹)).mul (hasDerivAt_pow 2 c))
  have h1 := ((hasDerivAt_const c ((1:ℝ) * (a^1)⁻¹)).mul (hasDerivAt_pow 1 c))
  have h2 := ((hasDerivAt_const c (((1:ℝ)/2) * (a^1)⁻¹ * u^1)).mul ((Real.hasDerivAt_log hc.ne').pow 1))
  have h3 := ((hasDerivAt_const c (((-1:ℝ)/12) * (a^1)⁻¹ * u^2)).mul ((hasDerivAt_pow 1 c).inv (pow_ne_zero 1 hc.ne')))
  have h4 := ((hasDerivAt_const c ((1:ℝ) * (u^1)⁻¹)).mul (hasDerivAt_pow 1 c))
  have h5 := ((hasDerivAt_const c ((1:ℝ))).mul ((Real.hasDerivAt_log hc.ne').pow 1))
  have h6 := ((hasDerivAt_const c (((-1:ℝ)/4) * u^1)).mul ((hasDerivAt_pow 1 c).inv (pow_ne_zero 1 hc.ne')))
  have h7 := ((hasDerivAt_const c (((1:ℝ)/2) * a^1 * (u^1)⁻¹)).mul ((Real.hasDerivAt_log hc.ne').pow 1))
  have h8 := ((hasDerivAt_const c (((-1:ℝ)/4) * a^1)).mul ((hasDerivAt_pow 1 c).inv (pow_ne_zero 1 hc.ne')))
  have h9 := ((hasDerivAt_const c (((7:ℝ)/12) * a^2 * (u^1)⁻¹)).mul ((hasDerivAt_pow 1 c).inv (pow_ne_zero 1 hc.ne')))
  have h10 := ((hasDerivAt_const c ((1:ℝ) * S^1 * (a^1)⁻¹ * (u^1)⁻¹)).mul (hasDerivAt_pow 1 c))
  have h11 := ((hasDerivAt_const c ((1:ℝ) * S^1 * (a^1)⁻¹)).mul ((Real.hasDerivAt_log hc.ne').pow 1))
  have h12 := ((hasDerivAt_const c (((-1:ℝ)/4) * S^1 * (a^1)⁻¹ * u^1)).mul ((hasDerivAt_pow 1 c).inv (pow_ne_zero 1 hc.ne')))
  have h13 := ((hasDerivAt_const c ((1:ℝ) * S^1 * (u^1)⁻¹)).mul ((Real.hasDerivAt_log hc.ne').pow 1))
  have h14 := ((hasDerivAt_const c (((-1:ℝ)/2) * S^1)).mul ((hasDerivAt_pow 1 c).inv (pow_ne_zero 1 hc.ne')))
  have h15 := ((hasDerivAt_const c (((3:ℝ)/4) * S^1 * a^1 * (u^1)⁻¹)).mul ((hasDerivAt_pow 1 c).inv (pow_ne_zero 1 hc.ne')))
  have h16 := ((hasDerivAt_const c (((1:ℝ)/2) * S^2 * (a^1)⁻¹ * (u^1)⁻¹)).mul ((Real.hasDerivAt_log hc.ne').pow 1))
  have h17 := ((hasDerivAt_const c (((-1:ℝ)/4) * S^2 * (a^1)⁻¹)).mul ((hasDerivAt_pow 1 c).inv (pow_ne_zero 1 hc.ne')))
  have h18 := ((hasDerivAt_const c (((1:ℝ)/4) * S^2 * (u^1)⁻¹)).mul ((hasDerivAt_pow 1 c).inv (pow_ne_zero 1 hc.ne')))
  have hd := ((((((((((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11).add h12).add h13).add h14).add h15).add h16).add h17).add h18)
  refine hd.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

noncomputable def M2 (S a : ℝ) : ℝ :=
  (((17:ℝ)/36) * (a^1)⁻¹)
  + (((-1:ℝ)/3) * (a^1)⁻¹ * (Real.log a)^1)
  + (((-7:ℝ)/8))
  + ((-1:ℝ) * (Real.log a)^1)
  + (((-7:ℝ)/12) * a^1)
  + ((1:ℝ) * a^1 * (Real.log a)^1)
  + (((1:ℝ)/4) * a^1 * (Real.log a)^2)
  + (((71:ℝ)/72) * a^2)
  + (((-7:ℝ)/12) * a^2 * (Real.log a)^1)
  + (((1:ℝ)/8) * S^1 * (a^1)⁻¹)
  + ((-1:ℝ) * S^1 * (a^1)⁻¹ * (Real.log a)^1)
  + (((-3:ℝ)/2) * S^1)
  + (((1:ℝ)/2) * S^1 * (Real.log a)^1)
  + (((1:ℝ)/2) * S^1 * (Real.log a)^2)
  + (((11:ℝ)/8) * S^1 * a^1)
  + (((-3:ℝ)/4) * S^1 * a^1 * (Real.log a)^1)
  + (((-1:ℝ)/2) * S^2 * (a^1)⁻¹)
  + (((-1:ℝ)/4) * S^2 * (a^1)⁻¹ * (Real.log a)^1)
  + (((1:ℝ)/4) * S^2 * (a^1)⁻¹ * (Real.log a)^2)
  + (((1:ℝ)/2) * S^2)
  + (((-1:ℝ)/4) * S^2 * (Real.log a)^1)

noncomputable def P2 (S a u : ℝ) : ℝ :=
  (((-1:ℝ)/3) * (a^1)⁻¹ * (Real.log u)^1)
  + ((-1:ℝ) * (a^1)⁻¹ * u^1)
  + (((1:ℝ)/2) * (a^1)⁻¹ * u^2)
  + (((1:ℝ)/4) * (a^1)⁻¹ * u^2 * (Real.log u)^1)
  + (((1:ℝ)/36) * (a^1)⁻¹ * u^3)
  + ((-1:ℝ) * (Real.log u)^1)
  + (((-1:ℝ)/4) * u^1)
  + ((1:ℝ) * u^1 * (Real.log u)^1)
  + (((1:ℝ)/8) * u^2)
  + (((-1:ℝ)/4) * a^1 * (Real.log u)^1)
  + (((1:ℝ)/4) * a^1 * (Real.log u)^2)
  + (((1:ℝ)/4) * a^1 * u^1)
  + (((-7:ℝ)/12) * a^2 * (u^1)⁻¹)
  + (((-7:ℝ)/12) * a^2 * (Real.log u)^1)
  + ((-1:ℝ) * S^1 * (a^1)⁻¹ * (Real.log u)^1)
  + (((-1:ℝ)/4) * S^1 * (a^1)⁻¹ * u^1)
  + ((1:ℝ) * S^1 * (a^1)⁻¹ * u^1 * (Real.log u)^1)
  + (((1:ℝ)/8) * S^1 * (a^1)⁻¹ * u^2)
  + (((-1:ℝ)/2) * S^1 * (Real.log u)^1)
  + (((1:ℝ)/2) * S^1 * (Real.log u)^2)
  + (((1:ℝ)/2) * S^1 * u^1)
  + (((-3:ℝ)/4) * S^1 * a^1 * (u^1)⁻¹)
  + (((-3:ℝ)/4) * S^1 * a^1 * (Real.log u)^1)
  + (((-1:ℝ)/4) * S^2 * (a^1)⁻¹ * (Real.log u)^1)
  + (((1:ℝ)/4) * S^2 * (a^1)⁻¹ * (Real.log u)^2)
  + (((1:ℝ)/4) * S^2 * (a^1)⁻¹ * u^1)
  + (((-1:ℝ)/4) * S^2 * (u^1)⁻¹)
  + (((-1:ℝ)/4) * S^2 * (Real.log u)^1)

set_option maxHeartbeats 4000000 in
theorem P2_deriv (S a u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (fun u : ℝ => P2 S a u) (M1 S a u) u := by
  unfold M1
  have h0 := ((hasDerivAt_const u (((-1:ℝ)/3) * (a^1)⁻¹)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h1 := ((hasDerivAt_const u ((-1:ℝ) * (a^1)⁻¹)).mul (hasDerivAt_pow 1 u))
  have h2 := ((hasDerivAt_const u (((1:ℝ)/2) * (a^1)⁻¹)).mul (hasDerivAt_pow 2 u))
  have h3 := (((hasDerivAt_const u (((1:ℝ)/4) * (a^1)⁻¹)).mul (hasDerivAt_pow 2 u)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h4 := ((hasDerivAt_const u (((1:ℝ)/36) * (a^1)⁻¹)).mul (hasDerivAt_pow 3 u))
  have h5 := ((hasDerivAt_const u ((-1:ℝ))).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h6 := ((hasDerivAt_const u (((-1:ℝ)/4))).mul (hasDerivAt_pow 1 u))
  have h7 := (((hasDerivAt_const u ((1:ℝ))).mul (hasDerivAt_pow 1 u)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h8 := ((hasDerivAt_const u (((1:ℝ)/8))).mul (hasDerivAt_pow 2 u))
  have h9 := ((hasDerivAt_const u (((-1:ℝ)/4) * a^1)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h10 := ((hasDerivAt_const u (((1:ℝ)/4) * a^1)).mul ((Real.hasDerivAt_log hu.ne').pow 2))
  have h11 := ((hasDerivAt_const u (((1:ℝ)/4) * a^1)).mul (hasDerivAt_pow 1 u))
  have h12 := ((hasDerivAt_const u (((-7:ℝ)/12) * a^2)).mul ((hasDerivAt_pow 1 u).inv (pow_ne_zero 1 hu.ne')))
  have h13 := ((hasDerivAt_const u (((-7:ℝ)/12) * a^2)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h14 := ((hasDerivAt_const u ((-1:ℝ) * S^1 * (a^1)⁻¹)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h15 := ((hasDerivAt_const u (((-1:ℝ)/4) * S^1 * (a^1)⁻¹)).mul (hasDerivAt_pow 1 u))
  have h16 := (((hasDerivAt_const u ((1:ℝ) * S^1 * (a^1)⁻¹)).mul (hasDerivAt_pow 1 u)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h17 := ((hasDerivAt_const u (((1:ℝ)/8) * S^1 * (a^1)⁻¹)).mul (hasDerivAt_pow 2 u))
  have h18 := ((hasDerivAt_const u (((-1:ℝ)/2) * S^1)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h19 := ((hasDerivAt_const u (((1:ℝ)/2) * S^1)).mul ((Real.hasDerivAt_log hu.ne').pow 2))
  have h20 := ((hasDerivAt_const u (((1:ℝ)/2) * S^1)).mul (hasDerivAt_pow 1 u))
  have h21 := ((hasDerivAt_const u (((-3:ℝ)/4) * S^1 * a^1)).mul ((hasDerivAt_pow 1 u).inv (pow_ne_zero 1 hu.ne')))
  have h22 := ((hasDerivAt_const u (((-3:ℝ)/4) * S^1 * a^1)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h23 := ((hasDerivAt_const u (((-1:ℝ)/4) * S^2 * (a^1)⁻¹)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have h24 := ((hasDerivAt_const u (((1:ℝ)/4) * S^2 * (a^1)⁻¹)).mul ((Real.hasDerivAt_log hu.ne').pow 2))
  have h25 := ((hasDerivAt_const u (((1:ℝ)/4) * S^2 * (a^1)⁻¹)).mul (hasDerivAt_pow 1 u))
  have h26 := ((hasDerivAt_const u (((-1:ℝ)/4) * S^2)).mul ((hasDerivAt_pow 1 u).inv (pow_ne_zero 1 hu.ne')))
  have h27 := ((hasDerivAt_const u (((-1:ℝ)/4) * S^2)).mul ((Real.hasDerivAt_log hu.ne').pow 1))
  have hd := (((((((((((((((((((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11).add h12).add h13).add h14).add h15).add h16).add h17).add h18).add h19).add h20).add h21).add h22).add h23).add h24).add h25).add h26).add h27)
  refine hd.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

noncomputable def STM0 (S b : ℝ) : ℝ :=
  (((-17:ℝ)/432))
  + (((17:ℝ)/36) * (Real.log b)^1)
  + (((-1:ℝ)/6) * (Real.log b)^2)
  + (((1:ℝ)/8) * b^1)
  + ((-1:ℝ) * b^1 * (Real.log b)^1)
  + (((-23:ℝ)/48) * b^2)
  + (((3:ℝ)/8) * b^2 * (Real.log b)^1)
  + (((1:ℝ)/8) * b^2 * (Real.log b)^2)
  + (((85:ℝ)/216) * b^3)
  + (((-7:ℝ)/36) * b^3 * (Real.log b)^1)
  + (((1:ℝ)/8) * S^1)
  + (((1:ℝ)/8) * S^1 * (Real.log b)^1)
  + (((-1:ℝ)/2) * S^1 * (Real.log b)^2)
  + ((-1:ℝ) * S^1 * b^1)
  + (((-1:ℝ)/2) * S^1 * b^1 * (Real.log b)^1)
  + (((1:ℝ)/2) * S^1 * b^1 * (Real.log b)^2)
  + (((7:ℝ)/8) * S^1 * b^2)
  + (((-3:ℝ)/8) * S^1 * b^2 * (Real.log b)^1)
  + (((-3:ℝ)/4) * S^2)
  + (((-1:ℝ)/2) * S^2 * (Real.log b)^1)
  + (((-1:ℝ)/8) * S^2 * (Real.log b)^2)
  + (((1:ℝ)/12) * S^2 * (Real.log b)^3)
  + (((3:ℝ)/4) * S^2 * b^1)
  + (((-1:ℝ)/4) * S^2 * b^1 * (Real.log b)^1)

noncomputable def P3 (S a : ℝ) : ℝ :=
  (((17:ℝ)/36) * (Real.log a)^1)
  + (((-1:ℝ)/6) * (Real.log a)^2)
  + (((1:ℝ)/8) * a^1)
  + ((-1:ℝ) * a^1 * (Real.log a)^1)
  + (((-23:ℝ)/48) * a^2)
  + (((3:ℝ)/8) * a^2 * (Real.log a)^1)
  + (((1:ℝ)/8) * a^2 * (Real.log a)^2)
  + (((85:ℝ)/216) * a^3)
  + (((-7:ℝ)/36) * a^3 * (Real.log a)^1)
  + (((1:ℝ)/8) * S^1 * (Real.log a)^1)
  + (((-1:ℝ)/2) * S^1 * (Real.log a)^2)
  + ((-1:ℝ) * S^1 * a^1)
  + (((-1:ℝ)/2) * S^1 * a^1 * (Real.log a)^1)
  + (((1:ℝ)/2) * S^1 * a^1 * (Real.log a)^2)
  + (((7:ℝ)/8) * S^1 * a^2)
  + (((-3:ℝ)/8) * S^1 * a^2 * (Real.log a)^1)
  + (((-1:ℝ)/2) * S^2 * (Real.log a)^1)
  + (((-1:ℝ)/8) * S^2 * (Real.log a)^2)
  + (((1:ℝ)/12) * S^2 * (Real.log a)^3)
  + (((3:ℝ)/4) * S^2 * a^1)
  + (((-1:ℝ)/4) * S^2 * a^1 * (Real.log a)^1)

set_option maxHeartbeats 4000000 in
theorem P3_deriv (S a : ℝ) (ha : 0 < a) :
    HasDerivAt (fun a : ℝ => P3 S a) (M2 S a) a := by
  unfold M2
  have h0 := ((hasDerivAt_const a (((17:ℝ)/36))).mul ((Real.hasDerivAt_log ha.ne').pow 1))
  have h1 := ((hasDerivAt_const a (((-1:ℝ)/6))).mul ((Real.hasDerivAt_log ha.ne').pow 2))
  have h2 := ((hasDerivAt_const a (((1:ℝ)/8))).mul (hasDerivAt_pow 1 a))
  have h3 := (((hasDerivAt_const a ((-1:ℝ))).mul (hasDerivAt_pow 1 a)).mul ((Real.hasDerivAt_log ha.ne').pow 1))
  have h4 := ((hasDerivAt_const a (((-23:ℝ)/48))).mul (hasDerivAt_pow 2 a))
  have h5 := (((hasDerivAt_const a (((3:ℝ)/8))).mul (hasDerivAt_pow 2 a)).mul ((Real.hasDerivAt_log ha.ne').pow 1))
  have h6 := (((hasDerivAt_const a (((1:ℝ)/8))).mul (hasDerivAt_pow 2 a)).mul ((Real.hasDerivAt_log ha.ne').pow 2))
  have h7 := ((hasDerivAt_const a (((85:ℝ)/216))).mul (hasDerivAt_pow 3 a))
  have h8 := (((hasDerivAt_const a (((-7:ℝ)/36))).mul (hasDerivAt_pow 3 a)).mul ((Real.hasDerivAt_log ha.ne').pow 1))
  have h9 := ((hasDerivAt_const a (((1:ℝ)/8) * S^1)).mul ((Real.hasDerivAt_log ha.ne').pow 1))
  have h10 := ((hasDerivAt_const a (((-1:ℝ)/2) * S^1)).mul ((Real.hasDerivAt_log ha.ne').pow 2))
  have h11 := ((hasDerivAt_const a ((-1:ℝ) * S^1)).mul (hasDerivAt_pow 1 a))
  have h12 := (((hasDerivAt_const a (((-1:ℝ)/2) * S^1)).mul (hasDerivAt_pow 1 a)).mul ((Real.hasDerivAt_log ha.ne').pow 1))
  have h13 := (((hasDerivAt_const a (((1:ℝ)/2) * S^1)).mul (hasDerivAt_pow 1 a)).mul ((Real.hasDerivAt_log ha.ne').pow 2))
  have h14 := ((hasDerivAt_const a (((7:ℝ)/8) * S^1)).mul (hasDerivAt_pow 2 a))
  have h15 := (((hasDerivAt_const a (((-3:ℝ)/8) * S^1)).mul (hasDerivAt_pow 2 a)).mul ((Real.hasDerivAt_log ha.ne').pow 1))
  have h16 := ((hasDerivAt_const a (((-1:ℝ)/2) * S^2)).mul ((Real.hasDerivAt_log ha.ne').pow 1))
  have h17 := ((hasDerivAt_const a (((-1:ℝ)/8) * S^2)).mul ((Real.hasDerivAt_log ha.ne').pow 2))
  have h18 := ((hasDerivAt_const a (((1:ℝ)/12) * S^2)).mul ((Real.hasDerivAt_log ha.ne').pow 3))
  have h19 := ((hasDerivAt_const a (((3:ℝ)/4) * S^2)).mul (hasDerivAt_pow 1 a))
  have h20 := (((hasDerivAt_const a (((-1:ℝ)/4) * S^2)).mul (hasDerivAt_pow 1 a)).mul ((Real.hasDerivAt_log ha.ne').pow 1))
  have hd := ((((((((((((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11).add h12).add h13).add h14).add h15).add h16).add h17).add h18).add h19).add h20)
  refine hd.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

noncomputable def STM1 (S b : ℝ) : ℝ :=
  (((-7:ℝ)/288))
  + (((-17:ℝ)/432) * (Real.log b)^1)
  + (((17:ℝ)/72) * (Real.log b)^2)
  + (((-1:ℝ)/18) * (Real.log b)^3)
  + (((1:ℝ)/8) * b^1)
  + (((1:ℝ)/8) * b^1 * (Real.log b)^1)
  + (((-1:ℝ)/2) * b^1 * (Real.log b)^2)
  + (((-83:ℝ)/96) * b^2)
  + (((-1:ℝ)/2) * b^2 * (Real.log b)^1)
  + (((3:ℝ)/16) * b^2 * (Real.log b)^2)
  + (((1:ℝ)/24) * b^2 * (Real.log b)^3)
  + (((55:ℝ)/72) * b^3)
  + (((-59:ℝ)/216) * b^3 * (Real.log b)^1)
  + (((3:ℝ)/32) * S^1)
  + (((1:ℝ)/8) * S^1 * (Real.log b)^1)
  + (((1:ℝ)/16) * S^1 * (Real.log b)^2)
  + (((-1:ℝ)/6) * S^1 * (Real.log b)^3)
  + (((-3:ℝ)/2) * S^1 * b^1)
  + ((-1:ℝ) * S^1 * b^1 * (Real.log b)^1)
  + (((-1:ℝ)/4) * S^1 * b^1 * (Real.log b)^2)
  + (((1:ℝ)/6) * S^1 * b^1 * (Real.log b)^3)
  + (((45:ℝ)/32) * S^1 * b^2)
  + (((-7:ℝ)/16) * S^1 * b^2 * (Real.log b)^1)
  + ((-1:ℝ) * S^2)
  + (((-3:ℝ)/4) * S^2 * (Real.log b)^1)
  + (((-1:ℝ)/4) * S^2 * (Real.log b)^2)
  + (((-1:ℝ)/24) * S^2 * (Real.log b)^3)
  + (((1:ℝ)/48) * S^2 * (Real.log b)^4)
  + ((1:ℝ) * S^2 * b^1)
  + (((-1:ℝ)/4) * S^2 * b^1 * (Real.log b)^1)

noncomputable def P4 (S x : ℝ) : ℝ :=
  (((-17:ℝ)/432) * (Real.log x)^1)
  + (((17:ℝ)/72) * (Real.log x)^2)
  + (((-1:ℝ)/18) * (Real.log x)^3)
  + (((1:ℝ)/8) * x^1)
  + (((1:ℝ)/8) * x^1 * (Real.log x)^1)
  + (((-1:ℝ)/2) * x^1 * (Real.log x)^2)
  + (((-83:ℝ)/96) * x^2)
  + (((-1:ℝ)/2) * x^2 * (Real.log x)^1)
  + (((3:ℝ)/16) * x^2 * (Real.log x)^2)
  + (((1:ℝ)/24) * x^2 * (Real.log x)^3)
  + (((55:ℝ)/72) * x^3)
  + (((-59:ℝ)/216) * x^3 * (Real.log x)^1)
  + (((1:ℝ)/8) * S^1 * (Real.log x)^1)
  + (((1:ℝ)/16) * S^1 * (Real.log x)^2)
  + (((-1:ℝ)/6) * S^1 * (Real.log x)^3)
  + (((-3:ℝ)/2) * S^1 * x^1)
  + ((-1:ℝ) * S^1 * x^1 * (Real.log x)^1)
  + (((-1:ℝ)/4) * S^1 * x^1 * (Real.log x)^2)
  + (((1:ℝ)/6) * S^1 * x^1 * (Real.log x)^3)
  + (((45:ℝ)/32) * S^1 * x^2)
  + (((-7:ℝ)/16) * S^1 * x^2 * (Real.log x)^1)
  + (((-3:ℝ)/4) * S^2 * (Real.log x)^1)
  + (((-1:ℝ)/4) * S^2 * (Real.log x)^2)
  + (((-1:ℝ)/24) * S^2 * (Real.log x)^3)
  + (((1:ℝ)/48) * S^2 * (Real.log x)^4)
  + ((1:ℝ) * S^2 * x^1)
  + (((-1:ℝ)/4) * S^2 * x^1 * (Real.log x)^1)

set_option maxHeartbeats 4000000 in
theorem P4_deriv (S x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => P4 S x) (STM0 (S + x) x / x) x := by
  unfold STM0
  have h0 := ((hasDerivAt_const x (((-17:ℝ)/432))).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h1 := ((hasDerivAt_const x (((17:ℝ)/72))).mul ((Real.hasDerivAt_log hx.ne').pow 2))
  have h2 := ((hasDerivAt_const x (((-1:ℝ)/18))).mul ((Real.hasDerivAt_log hx.ne').pow 3))
  have h3 := ((hasDerivAt_const x (((1:ℝ)/8))).mul (hasDerivAt_pow 1 x))
  have h4 := (((hasDerivAt_const x (((1:ℝ)/8))).mul (hasDerivAt_pow 1 x)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h5 := (((hasDerivAt_const x (((-1:ℝ)/2))).mul (hasDerivAt_pow 1 x)).mul ((Real.hasDerivAt_log hx.ne').pow 2))
  have h6 := ((hasDerivAt_const x (((-83:ℝ)/96))).mul (hasDerivAt_pow 2 x))
  have h7 := (((hasDerivAt_const x (((-1:ℝ)/2))).mul (hasDerivAt_pow 2 x)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h8 := (((hasDerivAt_const x (((3:ℝ)/16))).mul (hasDerivAt_pow 2 x)).mul ((Real.hasDerivAt_log hx.ne').pow 2))
  have h9 := (((hasDerivAt_const x (((1:ℝ)/24))).mul (hasDerivAt_pow 2 x)).mul ((Real.hasDerivAt_log hx.ne').pow 3))
  have h10 := ((hasDerivAt_const x (((55:ℝ)/72))).mul (hasDerivAt_pow 3 x))
  have h11 := (((hasDerivAt_const x (((-59:ℝ)/216))).mul (hasDerivAt_pow 3 x)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h12 := ((hasDerivAt_const x (((1:ℝ)/8) * S^1)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h13 := ((hasDerivAt_const x (((1:ℝ)/16) * S^1)).mul ((Real.hasDerivAt_log hx.ne').pow 2))
  have h14 := ((hasDerivAt_const x (((-1:ℝ)/6) * S^1)).mul ((Real.hasDerivAt_log hx.ne').pow 3))
  have h15 := ((hasDerivAt_const x (((-3:ℝ)/2) * S^1)).mul (hasDerivAt_pow 1 x))
  have h16 := (((hasDerivAt_const x ((-1:ℝ) * S^1)).mul (hasDerivAt_pow 1 x)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h17 := (((hasDerivAt_const x (((-1:ℝ)/4) * S^1)).mul (hasDerivAt_pow 1 x)).mul ((Real.hasDerivAt_log hx.ne').pow 2))
  have h18 := (((hasDerivAt_const x (((1:ℝ)/6) * S^1)).mul (hasDerivAt_pow 1 x)).mul ((Real.hasDerivAt_log hx.ne').pow 3))
  have h19 := ((hasDerivAt_const x (((45:ℝ)/32) * S^1)).mul (hasDerivAt_pow 2 x))
  have h20 := (((hasDerivAt_const x (((-7:ℝ)/16) * S^1)).mul (hasDerivAt_pow 2 x)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h21 := ((hasDerivAt_const x (((-3:ℝ)/4) * S^2)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h22 := ((hasDerivAt_const x (((-1:ℝ)/4) * S^2)).mul ((Real.hasDerivAt_log hx.ne').pow 2))
  have h23 := ((hasDerivAt_const x (((-1:ℝ)/24) * S^2)).mul ((Real.hasDerivAt_log hx.ne').pow 3))
  have h24 := ((hasDerivAt_const x (((1:ℝ)/48) * S^2)).mul ((Real.hasDerivAt_log hx.ne').pow 4))
  have h25 := ((hasDerivAt_const x ((1:ℝ) * S^2)).mul (hasDerivAt_pow 1 x))
  have h26 := (((hasDerivAt_const x (((-1:ℝ)/4) * S^2)).mul (hasDerivAt_pow 1 x)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have hd := ((((((((((((((((((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11).add h12).add h13).add h14).add h15).add h16).add h17).add h18).add h19).add h20).add h21).add h22).add h23).add h24).add h25).add h26)
  refine hd.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

noncomputable def STM2 (S b : ℝ) : ℝ :=
  (((-193:ℝ)/15552))
  + (((-7:ℝ)/288) * (Real.log b)^1)
  + (((-17:ℝ)/864) * (Real.log b)^2)
  + (((17:ℝ)/216) * (Real.log b)^3)
  + (((-1:ℝ)/72) * (Real.log b)^4)
  + (((3:ℝ)/32) * b^1)
  + (((1:ℝ)/8) * b^1 * (Real.log b)^1)
  + (((1:ℝ)/16) * b^1 * (Real.log b)^2)
  + (((-1:ℝ)/6) * b^1 * (Real.log b)^3)
  + (((-239:ℝ)/192) * b^2)
  + (((-7:ℝ)/8) * b^2 * (Real.log b)^1)
  + (((-1:ℝ)/4) * b^2 * (Real.log b)^2)
  + (((1:ℝ)/16) * b^2 * (Real.log b)^3)
  + (((1:ℝ)/96) * b^2 * (Real.log b)^4)
  + (((9047:ℝ)/7776) * b^3)
  + (((-415:ℝ)/1296) * b^3 * (Real.log b)^1)
  + (((1:ℝ)/16) * S^1)
  + (((3:ℝ)/32) * S^1 * (Real.log b)^1)
  + (((1:ℝ)/16) * S^1 * (Real.log b)^2)
  + (((1:ℝ)/48) * S^1 * (Real.log b)^3)
  + (((-1:ℝ)/24) * S^1 * (Real.log b)^4)
  + ((-2:ℝ) * S^1 * b^1)
  + (((-3:ℝ)/2) * S^1 * b^1 * (Real.log b)^1)
  + (((-1:ℝ)/2) * S^1 * b^1 * (Real.log b)^2)
  + (((-1:ℝ)/12) * S^1 * b^1 * (Real.log b)^3)
  + (((1:ℝ)/24) * S^1 * b^1 * (Real.log b)^4)
  + (((31:ℝ)/16) * S^1 * b^2)
  + (((-15:ℝ)/32) * S^1 * b^2 * (Real.log b)^1)
  + (((-5:ℝ)/4) * S^2)
  + ((-1:ℝ) * S^2 * (Real.log b)^1)
  + (((-3:ℝ)/8) * S^2 * (Real.log b)^2)
  + (((-1:ℝ)/12) * S^2 * (Real.log b)^3)
  + (((-1:ℝ)/96) * S^2 * (Real.log b)^4)
  + (((1:ℝ)/240) * S^2 * (Real.log b)^5)
  + (((5:ℝ)/4) * S^2 * b^1)
  + (((-1:ℝ)/4) * S^2 * b^1 * (Real.log b)^1)

noncomputable def P5 (S x : ℝ) : ℝ :=
  (((-7:ℝ)/288) * (Real.log x)^1)
  + (((-17:ℝ)/864) * (Real.log x)^2)
  + (((17:ℝ)/216) * (Real.log x)^3)
  + (((-1:ℝ)/72) * (Real.log x)^4)
  + (((3:ℝ)/32) * x^1)
  + (((1:ℝ)/8) * x^1 * (Real.log x)^1)
  + (((1:ℝ)/16) * x^1 * (Real.log x)^2)
  + (((-1:ℝ)/6) * x^1 * (Real.log x)^3)
  + (((-239:ℝ)/192) * x^2)
  + (((-7:ℝ)/8) * x^2 * (Real.log x)^1)
  + (((-1:ℝ)/4) * x^2 * (Real.log x)^2)
  + (((1:ℝ)/16) * x^2 * (Real.log x)^3)
  + (((1:ℝ)/96) * x^2 * (Real.log x)^4)
  + (((9047:ℝ)/7776) * x^3)
  + (((-415:ℝ)/1296) * x^3 * (Real.log x)^1)
  + (((3:ℝ)/32) * S^1 * (Real.log x)^1)
  + (((1:ℝ)/16) * S^1 * (Real.log x)^2)
  + (((1:ℝ)/48) * S^1 * (Real.log x)^3)
  + (((-1:ℝ)/24) * S^1 * (Real.log x)^4)
  + ((-2:ℝ) * S^1 * x^1)
  + (((-3:ℝ)/2) * S^1 * x^1 * (Real.log x)^1)
  + (((-1:ℝ)/2) * S^1 * x^1 * (Real.log x)^2)
  + (((-1:ℝ)/12) * S^1 * x^1 * (Real.log x)^3)
  + (((1:ℝ)/24) * S^1 * x^1 * (Real.log x)^4)
  + (((31:ℝ)/16) * S^1 * x^2)
  + (((-15:ℝ)/32) * S^1 * x^2 * (Real.log x)^1)
  + ((-1:ℝ) * S^2 * (Real.log x)^1)
  + (((-3:ℝ)/8) * S^2 * (Real.log x)^2)
  + (((-1:ℝ)/12) * S^2 * (Real.log x)^3)
  + (((-1:ℝ)/96) * S^2 * (Real.log x)^4)
  + (((1:ℝ)/240) * S^2 * (Real.log x)^5)
  + (((5:ℝ)/4) * S^2 * x^1)
  + (((-1:ℝ)/4) * S^2 * x^1 * (Real.log x)^1)

set_option maxHeartbeats 4000000 in
theorem P5_deriv (S x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => P5 S x) (STM1 (S + x) x / x) x := by
  unfold STM1
  have h0 := ((hasDerivAt_const x (((-7:ℝ)/288))).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h1 := ((hasDerivAt_const x (((-17:ℝ)/864))).mul ((Real.hasDerivAt_log hx.ne').pow 2))
  have h2 := ((hasDerivAt_const x (((17:ℝ)/216))).mul ((Real.hasDerivAt_log hx.ne').pow 3))
  have h3 := ((hasDerivAt_const x (((-1:ℝ)/72))).mul ((Real.hasDerivAt_log hx.ne').pow 4))
  have h4 := ((hasDerivAt_const x (((3:ℝ)/32))).mul (hasDerivAt_pow 1 x))
  have h5 := (((hasDerivAt_const x (((1:ℝ)/8))).mul (hasDerivAt_pow 1 x)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h6 := (((hasDerivAt_const x (((1:ℝ)/16))).mul (hasDerivAt_pow 1 x)).mul ((Real.hasDerivAt_log hx.ne').pow 2))
  have h7 := (((hasDerivAt_const x (((-1:ℝ)/6))).mul (hasDerivAt_pow 1 x)).mul ((Real.hasDerivAt_log hx.ne').pow 3))
  have h8 := ((hasDerivAt_const x (((-239:ℝ)/192))).mul (hasDerivAt_pow 2 x))
  have h9 := (((hasDerivAt_const x (((-7:ℝ)/8))).mul (hasDerivAt_pow 2 x)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h10 := (((hasDerivAt_const x (((-1:ℝ)/4))).mul (hasDerivAt_pow 2 x)).mul ((Real.hasDerivAt_log hx.ne').pow 2))
  have h11 := (((hasDerivAt_const x (((1:ℝ)/16))).mul (hasDerivAt_pow 2 x)).mul ((Real.hasDerivAt_log hx.ne').pow 3))
  have h12 := (((hasDerivAt_const x (((1:ℝ)/96))).mul (hasDerivAt_pow 2 x)).mul ((Real.hasDerivAt_log hx.ne').pow 4))
  have h13 := ((hasDerivAt_const x (((9047:ℝ)/7776))).mul (hasDerivAt_pow 3 x))
  have h14 := (((hasDerivAt_const x (((-415:ℝ)/1296))).mul (hasDerivAt_pow 3 x)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h15 := ((hasDerivAt_const x (((3:ℝ)/32) * S^1)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h16 := ((hasDerivAt_const x (((1:ℝ)/16) * S^1)).mul ((Real.hasDerivAt_log hx.ne').pow 2))
  have h17 := ((hasDerivAt_const x (((1:ℝ)/48) * S^1)).mul ((Real.hasDerivAt_log hx.ne').pow 3))
  have h18 := ((hasDerivAt_const x (((-1:ℝ)/24) * S^1)).mul ((Real.hasDerivAt_log hx.ne').pow 4))
  have h19 := ((hasDerivAt_const x ((-2:ℝ) * S^1)).mul (hasDerivAt_pow 1 x))
  have h20 := (((hasDerivAt_const x (((-3:ℝ)/2) * S^1)).mul (hasDerivAt_pow 1 x)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h21 := (((hasDerivAt_const x (((-1:ℝ)/2) * S^1)).mul (hasDerivAt_pow 1 x)).mul ((Real.hasDerivAt_log hx.ne').pow 2))
  have h22 := (((hasDerivAt_const x (((-1:ℝ)/12) * S^1)).mul (hasDerivAt_pow 1 x)).mul ((Real.hasDerivAt_log hx.ne').pow 3))
  have h23 := (((hasDerivAt_const x (((1:ℝ)/24) * S^1)).mul (hasDerivAt_pow 1 x)).mul ((Real.hasDerivAt_log hx.ne').pow 4))
  have h24 := ((hasDerivAt_const x (((31:ℝ)/16) * S^1)).mul (hasDerivAt_pow 2 x))
  have h25 := (((hasDerivAt_const x (((-15:ℝ)/32) * S^1)).mul (hasDerivAt_pow 2 x)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h26 := ((hasDerivAt_const x ((-1:ℝ) * S^2)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h27 := ((hasDerivAt_const x (((-3:ℝ)/8) * S^2)).mul ((Real.hasDerivAt_log hx.ne').pow 2))
  have h28 := ((hasDerivAt_const x (((-1:ℝ)/12) * S^2)).mul ((Real.hasDerivAt_log hx.ne').pow 3))
  have h29 := ((hasDerivAt_const x (((-1:ℝ)/96) * S^2)).mul ((Real.hasDerivAt_log hx.ne').pow 4))
  have h30 := ((hasDerivAt_const x (((1:ℝ)/240) * S^2)).mul ((Real.hasDerivAt_log hx.ne').pow 5))
  have h31 := ((hasDerivAt_const x (((5:ℝ)/4) * S^2)).mul (hasDerivAt_pow 1 x))
  have h32 := (((hasDerivAt_const x (((-1:ℝ)/4) * S^2)).mul (hasDerivAt_pow 1 x)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have hd := ((((((((((((((((((((((((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11).add h12).add h13).add h14).add h15).add h16).add h17).add h18).add h19).add h20).add h21).add h22).add h23).add h24).add h25).add h26).add h27).add h28).add h29).add h30).add h31).add h32)
  refine hd.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

noncomputable def STM2_at_two : ℝ :=
  (((70039:ℝ)/15552))
  + (((-15127:ℝ)/2592) * (Real.log 2)^1)
  + (((-773:ℝ)/864) * (Real.log 2)^2)
  + (((-1:ℝ)/216) * (Real.log 2)^3)
  + (((1:ℝ)/36) * (Real.log 2)^4)

noncomputable def STM3_at_two : ℝ :=
  (((574393:ℝ)/93312))
  + (((-4375:ℝ)/576) * (Real.log 2)^1)
  + (((-943:ℝ)/576) * (Real.log 2)^2)
  + (((-773:ℝ)/2592) * (Real.log 2)^3)
  + (((-1:ℝ)/864) * (Real.log 2)^4)
  + (((1:ℝ)/180) * (Real.log 2)^5)

noncomputable def P6 (x : ℝ) : ℝ :=
  (((-193:ℝ)/15552) * (Real.log x)^1)
  + (((-7:ℝ)/576) * (Real.log x)^2)
  + (((-17:ℝ)/2592) * (Real.log x)^3)
  + (((17:ℝ)/864) * (Real.log x)^4)
  + (((-1:ℝ)/360) * (Real.log x)^5)
  + (((1:ℝ)/16) * x^1)
  + (((3:ℝ)/32) * x^1 * (Real.log x)^1)
  + (((1:ℝ)/16) * x^1 * (Real.log x)^2)
  + (((1:ℝ)/48) * x^1 * (Real.log x)^3)
  + (((-1:ℝ)/24) * x^1 * (Real.log x)^4)
  + (((-623:ℝ)/384) * x^2)
  + (((-5:ℝ)/4) * x^2 * (Real.log x)^1)
  + (((-7:ℝ)/16) * x^2 * (Real.log x)^2)
  + (((-1:ℝ)/12) * x^2 * (Real.log x)^3)
  + (((1:ℝ)/64) * x^2 * (Real.log x)^4)
  + (((1:ℝ)/480) * x^2 * (Real.log x)^5)
  + (((18263:ℝ)/11664) * x^3)
  + (((-2693:ℝ)/7776) * x^3 * (Real.log x)^1)

set_option maxHeartbeats 4000000 in
theorem P6_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => P6 x) (STM2 x x / x) x := by
  unfold STM2
  have h0 := ((hasDerivAt_const x (((-193:ℝ)/15552))).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h1 := ((hasDerivAt_const x (((-7:ℝ)/576))).mul ((Real.hasDerivAt_log hx.ne').pow 2))
  have h2 := ((hasDerivAt_const x (((-17:ℝ)/2592))).mul ((Real.hasDerivAt_log hx.ne').pow 3))
  have h3 := ((hasDerivAt_const x (((17:ℝ)/864))).mul ((Real.hasDerivAt_log hx.ne').pow 4))
  have h4 := ((hasDerivAt_const x (((-1:ℝ)/360))).mul ((Real.hasDerivAt_log hx.ne').pow 5))
  have h5 := ((hasDerivAt_const x (((1:ℝ)/16))).mul (hasDerivAt_pow 1 x))
  have h6 := (((hasDerivAt_const x (((3:ℝ)/32))).mul (hasDerivAt_pow 1 x)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h7 := (((hasDerivAt_const x (((1:ℝ)/16))).mul (hasDerivAt_pow 1 x)).mul ((Real.hasDerivAt_log hx.ne').pow 2))
  have h8 := (((hasDerivAt_const x (((1:ℝ)/48))).mul (hasDerivAt_pow 1 x)).mul ((Real.hasDerivAt_log hx.ne').pow 3))
  have h9 := (((hasDerivAt_const x (((-1:ℝ)/24))).mul (hasDerivAt_pow 1 x)).mul ((Real.hasDerivAt_log hx.ne').pow 4))
  have h10 := ((hasDerivAt_const x (((-623:ℝ)/384))).mul (hasDerivAt_pow 2 x))
  have h11 := (((hasDerivAt_const x (((-5:ℝ)/4))).mul (hasDerivAt_pow 2 x)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have h12 := (((hasDerivAt_const x (((-7:ℝ)/16))).mul (hasDerivAt_pow 2 x)).mul ((Real.hasDerivAt_log hx.ne').pow 2))
  have h13 := (((hasDerivAt_const x (((-1:ℝ)/12))).mul (hasDerivAt_pow 2 x)).mul ((Real.hasDerivAt_log hx.ne').pow 3))
  have h14 := (((hasDerivAt_const x (((1:ℝ)/64))).mul (hasDerivAt_pow 2 x)).mul ((Real.hasDerivAt_log hx.ne').pow 4))
  have h15 := (((hasDerivAt_const x (((1:ℝ)/480))).mul (hasDerivAt_pow 2 x)).mul ((Real.hasDerivAt_log hx.ne').pow 5))
  have h16 := ((hasDerivAt_const x (((18263:ℝ)/11664))).mul (hasDerivAt_pow 3 x))
  have h17 := (((hasDerivAt_const x (((-2693:ℝ)/7776))).mul (hasDerivAt_pow 3 x)).mul ((Real.hasDerivAt_log hx.ne').pow 1))
  have hd := (((((((((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11).add h12).add h13).add h14).add h15).add h16).add h17)
  refine hd.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring


set_option maxHeartbeats 4000000 in
theorem int_c (S : ℝ) {a u : ℝ} (ha : 0 < a) (hu : 1 ≤ u) :
    (∫ c in (1:ℝ)..u, K0 S a u c) = M1 S a u := by
  have hu0 : 0 < u := by linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun c => P1 S a u c)]
  · unfold P1 M1
    simp only [pow_one, Real.log_one, one_pow, inv_one, ne_eq, one_ne_zero, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
    field_simp
    ring
  · intro c hc
    rw [uIcc_of_le hu] at hc
    exact P1_deriv S a u c ha hu0 (by linarith [hc.1])
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu]
    intro c hc
    have hc0 : c ≠ 0 := by linarith [hc.1]
    apply ContinuousAt.continuousWithinAt
    unfold K0
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    exact mul_ne_zero (mul_ne_zero ha.ne' hu0.ne') (pow_ne_zero 2 hc0)

set_option maxHeartbeats 4000000 in
theorem int_u (S : ℝ) {a : ℝ} (ha : 1 ≤ a) :
    (∫ u in (1:ℝ)..a, M1 S a u) = M2 S a := by
  have ha0 : 0 < a := by linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => P2 S a u)]
  · unfold P2 M2
    simp only [pow_one, Real.log_one, one_pow, inv_one, ne_eq, one_ne_zero, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
    field_simp
    ring
  · intro u hu
    rw [uIcc_of_le ha] at hu
    exact P2_deriv S a u ha0 (by linarith [hu.1])
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha]
    intro u hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    apply ContinuousAt.continuousWithinAt
    unfold M1
    fun_prop (disch := simp_all)

set_option maxHeartbeats 4000000 in
theorem int_a (S : ℝ) {b : ℝ} (hb : 1 ≤ b) :
    (∫ a in (1:ℝ)..b, M2 S a) = STM0 S b := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun a => P3 S a)]
  · unfold P3 STM0
    simp only [pow_one, Real.log_one, one_pow, inv_one, ne_eq, one_ne_zero, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
    field_simp
    ring
  · intro a ha
    rw [uIcc_of_le hb] at ha
    exact P3_deriv S a (by linarith [ha.1])
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    intro a ha
    have ha0 : a ≠ 0 := by linarith [ha.1]
    apply ContinuousAt.continuousWithinAt
    unfold M2
    fun_prop (disch := simp_all)

theorem stm0_eq {S b : ℝ} (hS : 0 ≤ S) (hb1 : 1 ≤ b) (hb2 : b ≤ 2) :
    scalarTailMass 0 S b = STM0 S b := by
  rw [scalarTailMass_zero_triple hS hb1 hb2, ← int_a S hb1]
  apply intervalIntegral.integral_congr
  intro a ha
  rw [uIcc_of_le hb1] at ha
  have ha0 : 0 < a := by linarith [ha.1]
  dsimp only
  rw [← int_u S ha.1]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ha.1] at hu
  have hu0 : 0 < u := by linarith [hu.1]
  dsimp only
  rw [← int_c S ha0 hu.1]
  apply intervalIntegral.integral_congr
  intro c hc
  rw [uIcc_of_le hu.1] at hc
  have hc0 : c ≠ 0 := by linarith [hc.1]
  unfold lastWindowCoefficient K0
  field_simp

set_option maxHeartbeats 4000000 in
theorem stm1_eq {S b : ℝ} (hS : 0 ≤ S) (hb1 : 1 ≤ b) (hb2 : b ≤ 2) :
    scalarTailMass 1 S b = STM1 S b := by
  rw [show (1:ℕ) = 0 + 1 from rfl, scalarTailMass_succ 0 hS hb1 hb2]
  have hcongr : (∫ x in (1:ℝ)..b, scalarTailMass 0 (S + x) x / x) =
      ∫ x in (1:ℝ)..b, STM0 (S + x) x / x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hb1] at hx
    dsimp only
    rw [stm0_eq (by linarith [hx.1]) hx.1 (hx.2.trans hb2)]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => P4 S x)]
  · unfold P4 STM1
    simp only [pow_one, Real.log_one, one_pow, inv_one, ne_eq, one_ne_zero, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
    field_simp
    ring
  · intro x hx
    rw [uIcc_of_le hb1] at hx
    exact P4_deriv S x (by linarith [hx.1])
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb1]
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    apply ContinuousAt.continuousWithinAt
    unfold STM0
    fun_prop (disch := simp_all)

set_option maxHeartbeats 4000000 in
theorem stm2_eq {S b : ℝ} (hS : 0 ≤ S) (hb1 : 1 ≤ b) (hb2 : b ≤ 2) :
    scalarTailMass 2 S b = STM2 S b := by
  rw [show (2:ℕ) = 1 + 1 from rfl, scalarTailMass_succ 1 hS hb1 hb2]
  have hcongr : (∫ x in (1:ℝ)..b, scalarTailMass 1 (S + x) x / x) =
      ∫ x in (1:ℝ)..b, STM1 (S + x) x / x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hb1] at hx
    dsimp only
    rw [stm1_eq (by linarith [hx.1]) hx.1 (hx.2.trans hb2)]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => P5 S x)]
  · unfold P5 STM2
    simp only [pow_one, Real.log_one, one_pow, inv_one, ne_eq, one_ne_zero, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
    field_simp
    ring
  · intro x hx
    rw [uIcc_of_le hb1] at hx
    exact P5_deriv S x (by linarith [hx.1])
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb1]
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    apply ContinuousAt.continuousWithinAt
    unfold STM1
    fun_prop (disch := simp_all)

set_option maxHeartbeats 4000000 in
theorem stm2_zero_two : scalarTailMass 2 0 2 = STM2_at_two := by
  rw [stm2_eq le_rfl (by norm_num) le_rfl]
  unfold STM2 STM2_at_two
  simp only [pow_one, Real.log_one, one_pow, inv_one, ne_eq, one_ne_zero, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  norm_num
  ring

set_option maxHeartbeats 4000000 in
theorem stm3_zero_two : scalarTailMass 3 0 2 = STM3_at_two := by
  rw [show (3:ℕ) = 2 + 1 from rfl, scalarTailMass_succ 2 le_rfl (by norm_num) le_rfl]
  have hcongr : (∫ x in (1:ℝ)..2, scalarTailMass 2 (0 + x) x / x) =
      ∫ x in (1:ℝ)..2, STM2 x x / x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
    dsimp only
    rw [zero_add, stm2_eq (by linarith [hx.1]) hx.1 hx.2]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P6)]
  · unfold P6 STM3_at_two
    simp only [pow_one, Real.log_one, one_pow, inv_one, ne_eq, one_ne_zero, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
    norm_num
    ring
  · intro x hx
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
    exact P6_deriv x (by linarith [hx.1])
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    apply ContinuousAt.continuousWithinAt
    unfold STM2
    fun_prop (disch := simp_all)

theorem loss_five_le : omissionLossTerm 4 ≤ STM2_at_two :=
  (actual_loss_le_scalarTailMass 2).trans (le_of_eq stm2_zero_two)

theorem loss_six_le : omissionLossTerm 5 ≤ STM3_at_two :=
  (actual_loss_le_scalarTailMass 3).trans (le_of_eq stm3_zero_two)

end LogGain.TailMassClosed

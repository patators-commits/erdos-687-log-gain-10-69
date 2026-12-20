/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.LossFour
public import JacobsthalLogGain.TailMassClosed
public import JacobsthalLogGain.SharpCostMassBound

@[expose] public section

/-! The reference margin needed for exponent `2 + 10/69`: exact first four losses,
    closed-form `scalarTailMass` bounds for the fifth and sixth losses (`TailMassClosed`),
    OpenAI's factorial majorant from the seventh loss on, and `costMass_lt_sharp`. -/
namespace LogGain.TenSixtyNinthsReference
open OAI.Erdos970
open ErdosOmissionBindings ErdosOmissionTail ErdosContinuousOmission
open ErdosBoundaryIntegral ErdosBoundaryLoss
open Erdos970Dependency.InvariantCostBound
open LogGain.LossFour LogGain.TailMassClosed

theorem weighted_tail7_hasSum :
    HasSum (fun n : ℕ => weightedExpTerm (Real.log 2) (n+7))
      (1 + 2*Real.log 2 - (5:ℝ)/2*(Real.log 2)^2 - (8:ℝ)/3*(Real.log 2)^3
        - (25:ℝ)/24*(Real.log 2)^4 - (3:ℝ)/10*(Real.log 2)^5
        - (49:ℝ)/720*(Real.log 2)^6) := by
  have hh := (hasSum_nat_add_iff' 7).mpr (weightedExpTerm_hasSum (Real.log 2))
  rw [Real.exp_log (by norm_num : (0:ℝ)<2)] at hh
  convert! hh using 1
  norm_num [weightedExpTerm, expTerm, Finset.sum_range_succ]
  ring

theorem omission_tail6_le :
    (∑' n : ℕ, omissionLossTerm (n+6)) ≤
      (1:ℝ)/2*(3/Real.log 2-2)*(1 + 2*Real.log 2 - (5:ℝ)/2*(Real.log 2)^2
        - (8:ℝ)/3*(Real.log 2)^3 - (25:ℝ)/24*(Real.log 2)^4
        - (3:ℝ)/10*(Real.log 2)^5 - (49:ℝ)/720*(Real.log 2)^6) := by
  have hl : Summable (fun n : ℕ => omissionLossTerm (n+6)) :=
    actual_loss_summable.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have hu := weighted_tail7_hasSum.summable.mul_left ((1:ℝ)/2*(3/Real.log 2-2))
  have hb : ∀ n : ℕ, omissionLossTerm (n+6) ≤
      (1:ℝ)/2*(3/Real.log 2-2)*weightedExpTerm (Real.log 2) (n+7) := by
    intro n
    have h := actual_omission_factorial_bound (n+3)
    rw [show n+3+3 = n+6 by omega, show n+3+4 = n+7 by omega] at h
    exact h
  have hh := hl.tsum_le_tsum hb hu
  rw [tsum_mul_left, weighted_tail7_hasSum.tsum_eq] at hh
  exact hh

set_option maxHeartbeats 4000000 in
theorem integral_gt_10_69 : (3585:ℝ)/10000 < signedCoefficientI := by
  have hsplit := actual_loss_summable.sum_add_tsum_nat_add 6
  have htotal := actual_signed_loss_series
  have htail := omission_tail6_le
  have hl5 := loss_five_le
  have hl6 := loss_six_le
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsplit
  rw [actual_first_loss_eq_one, actual_second_loss_value, actual_third_loss_value,
    fourth_loss_value] at hsplit
  unfold L4closed at hsplit
  unfold STM2_at_two at hl5
  unfold STM3_at_two at hl6
  have hlo : (6931471803:ℝ)/10^10 < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hhi : Real.log 2 < (6931471808:ℝ)/10^10 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  set l := Real.log 2 with hl_def
  have hl0 : (0:ℝ) ≤ (6931471803:ℝ)/10^10 := by norm_num
  have hlpos : 0 < l := lt_of_le_of_lt hl0 hlo
  have h2lo : ((6931471803:ℝ)/10^10)^2 < l^2 := pow_lt_pow_left₀ hlo hl0 (by norm_num)
  have h3lo : ((6931471803:ℝ)/10^10)^3 < l^3 := pow_lt_pow_left₀ hlo hl0 (by norm_num)
  have h4lo : ((6931471803:ℝ)/10^10)^4 < l^4 := pow_lt_pow_left₀ hlo hl0 (by norm_num)
  have h5lo : ((6931471803:ℝ)/10^10)^5 < l^5 := pow_lt_pow_left₀ hlo hl0 (by norm_num)
  have h6lo : ((6931471803:ℝ)/10^10)^6 < l^6 := pow_lt_pow_left₀ hlo hl0 (by norm_num)
  have h2hi : l^2 < ((6931471808:ℝ)/10^10)^2 := pow_lt_pow_left₀ hhi hlpos.le (by norm_num)
  have h3hi : l^3 < ((6931471808:ℝ)/10^10)^3 := pow_lt_pow_left₀ hhi hlpos.le (by norm_num)
  have h4hi : l^4 < ((6931471808:ℝ)/10^10)^4 := pow_lt_pow_left₀ hhi hlpos.le (by norm_num)
  have h5hi : l^5 < ((6931471808:ℝ)/10^10)^5 := pow_lt_pow_left₀ hhi hlpos.le (by norm_num)
  have h6hi : l^6 < ((6931471808:ℝ)/10^10)^6 := pow_lt_pow_left₀ hhi hlpos.le (by norm_num)
  have hF0 : 0 < 3/l - 2 := by
    have : 3/l > 2 := by
      rw [gt_iff_lt, lt_div_iff₀ hlpos]
      linarith
    linarith
  have hF : 3/l - 2 < 3/((6931471803:ℝ)/10^10) - 2 := by
    have := div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 3) (by norm_num) hlo
    linarith
  have hQ0 : 0 ≤ 1 + 2*l - (5:ℝ)/2*l^2 - (8:ℝ)/3*l^3 - (25:ℝ)/24*l^4
      - (3:ℝ)/10*l^5 - (49:ℝ)/720*l^6 := by
    have hsum_nonneg : 0 ≤ ∑' n : ℕ, weightedExpTerm l (n+7) :=
      tsum_nonneg (fun n => by unfold weightedExpTerm expTerm; positivity)
    rw [weighted_tail7_hasSum.tsum_eq] at hsum_nonneg
    exact hsum_nonneg
  have hQ : 1 + 2*l - (5:ℝ)/2*l^2 - (8:ℝ)/3*l^3 - (25:ℝ)/24*l^4
      - (3:ℝ)/10*l^5 - (49:ℝ)/720*l^6 ≤
      1 + 2*((6931471808:ℝ)/10^10) - (5:ℝ)/2*((6931471803:ℝ)/10^10)^2
        - (8:ℝ)/3*((6931471803:ℝ)/10^10)^3 - (25:ℝ)/24*((6931471803:ℝ)/10^10)^4
        - (3:ℝ)/10*((6931471803:ℝ)/10^10)^5 - (49:ℝ)/720*((6931471803:ℝ)/10^10)^6 := by
    linarith
  have hprod : (1:ℝ)/2*(3/l-2)*(1 + 2*l - (5:ℝ)/2*l^2 - (8:ℝ)/3*l^3 - (25:ℝ)/24*l^4
      - (3:ℝ)/10*l^5 - (49:ℝ)/720*l^6) ≤
      (1:ℝ)/2*((3/((6931471803:ℝ)/10^10)-2)*
        (1 + 2*((6931471808:ℝ)/10^10) - (5:ℝ)/2*((6931471803:ℝ)/10^10)^2
          - (8:ℝ)/3*((6931471803:ℝ)/10^10)^3 - (25:ℝ)/24*((6931471803:ℝ)/10^10)^4
          - (3:ℝ)/10*((6931471803:ℝ)/10^10)^5 - (49:ℝ)/720*((6931471803:ℝ)/10^10)^6)) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul hF.le hQ hQ0 (by norm_num)
  linarith

theorem reference_margin_10_69 :
    (1453:ℝ)/10000 < -(1:ℝ)/100 + 2*signedCoefficientI/costMass := by
  have hI := integral_gt_10_69
  have hM := LogGain.SharpCostBound.costMass_lt_sharp
  have hpos := costMass_pos
  have h : (1553:ℝ)/10000 < 2*signedCoefficientI/costMass := by
    apply (lt_div_iff₀ hpos).mpr
    linarith
  linarith

end LogGain.TenSixtyNinthsReference

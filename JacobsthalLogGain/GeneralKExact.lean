/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JacobsthalLogGain.GeneralKMargin
public import JacobsthalLogGain.GeneralKMarginEighth
public import JacobsthalLogGain.GeneralKMarginTenSixtyNinths
public import JacobsthalLogGain.HighRetentionCore
public import JacobsthalLogGain.HighRetentionEighth
public import JacobsthalLogGain.HighRetentionTenSixtyNinths

@[expose] public section

namespace LogGain.GeneralK
open Filter Asymptotics

theorem signed_jacobsthal_log_1_32 :
    (fun k : ℕ => (jacobsthalFunction k:ℝ)) =O[atTop]
      (fun k : ℕ => (k:ℝ)^2/(Real.log k)^(1/32:ℝ)) :=
  signed_log_1_32_of_core LogGain.Source.sharp_core_pointwise

theorem signed_jacobsthal_log_1_8 :
    (fun k : ℕ => (jacobsthalFunction k:ℝ)) =O[atTop]
      (fun k : ℕ => (k:ℝ)^2/(Real.log k)^(1/8:ℝ)) :=
  signed_log_1_8_of_core LogGain.Source.eighth_core_pointwise

theorem signed_jacobsthal_log_10_69 :
    (fun k : ℕ => (jacobsthalFunction k:ℝ)) =O[atTop]
      (fun k : ℕ => (k:ℝ)^2/(Real.log k)^(10/69:ℝ)) :=
  signed_log_10_69_of_core LogGain.Source.ten_sixty_ninths_core_pointwise

end LogGain.GeneralK

import Finch.Locator
import Finch.Strict
import Finch.Digits

namespace Finch

noncomputable section

open Filter Topology

def z100 : ℕ :=
  14274509953517540943010338847687430739255972931280865359216948136862800933348975893240006212405122075

def a101 : ℕ :=
  588655386067033223340388964256944659873345893292184614671496064215156661215226187648639436118231920652807260959659572989142919538643525928007838931077423276684366471179044500959773812427829610808063045544842019439256499780722805856833776819113

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem locationCheck : locate a101 (p101^2) z100 (10^100) 336 1 1 1 3 = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem sampleCheck : A p101 = a101 := by
  have he : (sample 404 p101).1 = a101 := by decide +kernel
  rw [sample_eq upperCheck.2.1] at he
  exact he

theorem witness_above : digitalMin < scaled A p101 := strict_min upperCheck.1

theorem location_natural {n r : ℕ} (hr : 336 ≤ r) (hn : Cell r 1 n)
    (hu : scaled A n < scaled A p101) :
    z100*2^r ≤ n*10^100 ∧ n*10^100 ≤ (z100+1)*2^r := by
  have hp := upperCheck.1
  have ho := hn.pos
  unfold scaled at hu
  rw [div_lt_div_iff₀ (by positivity) (by positivity),sampleCheck,mul_comm (A n:ℝ)] at hu
  have hh : p101^2*A n < a101*n^2 := by exact_mod_cast hu
  have he := locate_sound (m := a101) (l := p101^2) (t := z100) (d := 10^100)
    (f := 1) (p := 1) (by simpa only [A_one,weight_one] using locationCheck)
    hr hn.1 hn.2.le hh
  simpa only [Nat.mul_one] using he

theorem location {n r : ℕ} (hr : 336 ≤ r) (hn : Cell r 1 n)
    (hu : scaled A n < scaled A p101) :
    (n:ℝ) / 2^r ∈ Set.Icc ((z100:ℝ)/10^100) (((z100:ℝ)+1)/10^100) := by
  obtain ⟨hl,hh⟩ := location_natural hr hn hu
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hl
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hh

end
end Finch

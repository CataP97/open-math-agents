import FermatHigherSupplyCore
import FermatHigherCross

/-! Supply from odd components outside the selected Fermat factors. -/

namespace Erdos1052FermatHigher

open Finset Erdos1052FermatKernel

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem outside_supply_F21 {n : ℕ} {S : Finset ℕ} (h : Branch n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) (hSmall : ∃ z ∈ S, z < 2424833)
    (ha : padicValNat 2 n % (2^22) = 2^21) :
    65 ≤ S.card + outsideSupply n {4485296422913} := by
  let p := 4485296422913
  have hForced := forced_F21 h ha
  have hPrim : p.Prime := prime_4485296422913
  have hMember : p ∈ S := kernel_mem_of_forced_power hS hPrim (by decide +kernel)
    (by decide +kernel) hForced
  have hInfo : Seed (2^21) p :=
    ⟨hPrim,by decide +kernel,by decide +kernel,factor_F21_4485296422913,
      square_not_factor_F21_4485296422913,by decide +kernel⟩
  have hBalance := demand_le_joint_supply (b := 2^21) h (by decide +kernel)
    (by decide +kernel) ha hS (singleton_subset_iff.mpr hMember)
    (fun q hq => (mem_singleton.mp hq).symm ▸ hInfo)
    (fun q hq => (mem_singleton.mp hq).symm ▸ (by decide +kernel : 2424833 ≤ p)) hSmall
  have hD : 64 ≤ n.factorization p := (hPrim.pow_dvd_iff_le_factorization h.perfect.2.ne').mp hForced
  have hSelf := self_supply_zero hPrim ((by decide : 0 < 64).trans_le hD)
  simp only [totalDemand,internalSupply,sum_singleton,hSelf,add_zero] at hBalance
  exact le_trans (Nat.add_le_add_right hD 1) hBalance

theorem outside_supply_F30 {n : ℕ} {S : Finset ℕ} (h : Branch n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) (hSmall : ∃ z ∈ S, z < 2424833)
    (ha : padicValNat 2 n % (2^31) = 2^30) :
    131 ≤ S.card + outsideSupply n {640126220763137,1095981164658689} ∧
      (2^31 ≤ totalDemand n {640126220763137,1095981164658689} →
        1610612735 ≤ S.card + outsideSupply n {640126220763137,1095981164658689}) := by
  obtain ⟨hP,hQ⟩ := forced_F30 h ha
  obtain ⟨hL,hH⟩ := paired_seed_outside_supply (b := 2^30) (T := 2^31)
    (p := 640126220763137) (q := 1095981164658689) (d := 128) (e := 2) h
    (by decide +kernel) (by decide +kernel) ha hS hSmall
    ⟨prime_640126220763137,by decide +kernel,by decide +kernel,factor_F30_640126220763137,
      square_not_factor_F30_640126220763137,by decide +kernel⟩
    ⟨prime_1095981164658689,by decide +kernel,by decide +kernel,factor_F30_1095981164658689,
      square_not_factor_F30_1095981164658689,by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hP hQ (by decide +kernel)
    base_F30_pq base_F30_qp (fun _ hf => cross_F30_pq hf)
    (fun _ hf => (by decide +kernel : 2^31 ∣ (2:ℕ)^32).trans (cross_F30_qp hf))
  refine ⟨hL,fun hE => ?_⟩
  have hn : 4*(1610612735:ℕ)+4 = 3*2^31 := by decide +kernel
  exact le_of_mul_le_mul_left (Nat.add_le_add_iff_right.mp (hn.trans_le (hH hE)))
    (by decide : 0 < (4:ℕ))

theorem outside_supply_F36 {n : ℕ} {S : Finset ℕ} (h : Branch n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) (hSmall : ∃ z ∈ S, z < 2424833)
    (ha : padicValNat 2 n % (2^37) = 2^36) :
    69 ≤ S.card + outsideSupply n {1033434552359452673,2748779069441} ∧
      (2^37 ≤ totalDemand n {1033434552359452673,2748779069441} →
        103079215103 ≤ S.card + outsideSupply n {1033434552359452673,2748779069441}) := by
  obtain ⟨hQ,hP⟩ := forced_F36 h ha
  obtain ⟨hL,hH⟩ := paired_seed_outside_supply (b := 2^36) (T := 2^37)
    (p := 1033434552359452673) (q := 2748779069441) (d := 64) (e := 4) h
    (by decide +kernel) (by decide +kernel) ha hS hSmall
    ⟨prime_1033434552359452673,by decide +kernel,by decide +kernel,factor_F36_1033434552359452673,
      square_not_factor_F36_1033434552359452673,by decide +kernel⟩
    ⟨prime_2748779069441,by decide +kernel,by decide +kernel,factor_F36_2748779069441,
      square_not_factor_F36_2748779069441,by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hP hQ (by decide +kernel)
    base_F36_pq base_F36_qp (fun _ hf => cross_F36_pq hf)
    (fun _ hf => (by decide +kernel : 2^37 ∣ (2:ℕ)^38).trans (cross_F36_qp hf))
  refine ⟨hL,fun hE => ?_⟩
  have hn : 4*(103079215103:ℕ)+4 = 3*2^37 := by decide +kernel
  exact le_of_mul_le_mul_left (Nat.add_le_add_iff_right.mp (hn.trans_le (hH hE)))
    (by decide : 0 < (4:ℕ))

/-- Both thick branches have a repeated prime below the tracked factors. -/
theorem smaller_repeat_thick_607 {S : Finset ℕ}
    (hDen : ∀ z ∈ S, S.card + 3 ≤ z)
    (hAdmissible : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hThick : 5001 / 5000 < ∏ z ∈ S, (1+5/(z : ℚ))) :
    S.card ≤ 44 ∧ ∃ z ∈ S, z < 2424833 := by
  have hCard := thick_607_kernel_card_le_fortyfour hDen hAdmissible hThick
  exact ⟨hCard,kernel_has_small_member_of_mass (M := 2424833) (by decide +kernel) hCard
    (by decide +kernel) hThick⟩

theorem smaller_repeat_thick_991_1783 {S : Finset ℕ}
    (hDen : ∀ z ∈ S, S.card + 3 ≤ z)
    (hAdmissible : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hThick : 2501 / 2500 < ∏ z ∈ S, (1+5/(z : ℚ))) :
    S.card ≤ 20 ∧ ∃ z ∈ S, z < 2424833 := by
  have hCard := thick_kernel_card_le_twenty hDen hAdmissible hThick
  exact ⟨hCard,kernel_has_small_member_of_mass (M := 2424833) (by decide +kernel) hCard
    (by decide +kernel) hThick⟩

#print axioms outside_supply_F21
#print axioms outside_supply_F30
#print axioms outside_supply_F36
#print axioms smaller_repeat_thick_607
#print axioms smaller_repeat_thick_991_1783

end Erdos1052FermatHigher

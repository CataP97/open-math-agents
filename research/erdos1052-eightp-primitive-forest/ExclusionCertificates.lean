import PrimitiveBlock

/-! Prime paths replayed separately by the Lean kernel. -/

namespace Erdos1052EightPrime

open Finset

def HasForbiddenPath (p : ℕ) : Prop :=
  ∃ q r : ℕ, q.Prime ∧ 3 < q ∧ q ≠ 257 ∧ (q ∣ 2 ^ (8 * p) + 1) ∧
    PrimePath q r ∧ r ∈ fixedPrimes

theorem excludes {p C : ℕ} {S : Finset ℕ}
    (hC : C * 257 = 2 ^ (8 * p) + 1)
    (hroot : ∀ q : ℕ, q.Prime → 3 < q → q ∣ C → q ∈ S)
    (hclosed : ∀ q ∈ S, ∀ s, s.Prime → 3 < s → s ∣ q + 1 → s ∈ S)
    (hf : Disjoint S fixedPrimes) (h : HasForbiddenPath p) : False := by
  obtain ⟨q, r, hq, hgt, hneq, hdvd, hpath, hr⟩ := h
  exact forbidden_binary_path hC hroot hclosed hf hq hgt hneq hdvd hpath hr

#print axioms excludes

theorem excludes_6073 : HasForbiddenPath 6073 := by
  have hres : (2 : ZMod 388673) ^ 48584 = 388672 := by reduce_mod_char
  have hsign : (388672 : ZMod 388673) = -1 := by decide +kernel
  have hmod : (2 : ZMod 388673) ^ (8 * 6073) = -1 := hres.trans hsign
  refine ⟨388673, 11, by norm_num, by decide, by decide, binary_dvd_of_zmod hmod, ?_, ?_⟩
  ·
    refine PrimePath.next (q := 11) (by norm_num) (by decide) (by decide +kernel) ?_
    exact PrimePath.stay 11
  · decide +kernel

#print axioms excludes_6073

theorem excludes_6079 : HasForbiddenPath 6079 := by
  have hres : (2 : ZMod 389057) ^ 48632 = 389056 := by reduce_mod_char
  have hsign : (389056 : ZMod 389057) = -1 := by decide +kernel
  have hmod : (2 : ZMod 389057) ^ (8 * 6079) = -1 := hres.trans hsign
  refine ⟨389057, 7, by norm_num, by decide, by decide, binary_dvd_of_zmod hmod, ?_, ?_⟩
  ·
    refine PrimePath.next (q := 1063) (by norm_num) (by decide) (by decide +kernel) ?_
    refine PrimePath.next (q := 7) (by norm_num) (by decide) (by decide +kernel) ?_
    exact PrimePath.stay 7
  · decide +kernel

#print axioms excludes_6079

theorem excludes_6469 : HasForbiddenPath 6469 := by
  have hres : (2 : ZMod 414017) ^ 51752 = 414016 := by reduce_mod_char
  have hsign : (414016 : ZMod 414017) = -1 := by decide +kernel
  have hmod : (2 : ZMod 414017) ^ (8 * 6469) = -1 := hres.trans hsign
  refine ⟨414017, 11, by norm_num, by decide, by decide, binary_dvd_of_zmod hmod, ?_, ?_⟩
  ·
    refine PrimePath.next (q := 11) (by norm_num) (by decide) (by decide +kernel) ?_
    exact PrimePath.stay 11
  · decide +kernel

#print axioms excludes_6469

theorem excludes_6823 : HasForbiddenPath 6823 := by
  have hres : (2 : ZMod 436673) ^ 54584 = 436672 := by reduce_mod_char
  have hsign : (436672 : ZMod 436673) = -1 := by decide +kernel
  have hmod : (2 : ZMod 436673) ^ (8 * 6823) = -1 := hres.trans hsign
  refine ⟨436673, 7, by norm_num, by decide, by decide, binary_dvd_of_zmod hmod, ?_, ?_⟩
  ·
    refine PrimePath.next (q := 7) (by norm_num) (by decide) (by decide +kernel) ?_
    exact PrimePath.stay 7
  · decide +kernel

#print axioms excludes_6823

theorem excludes_7789 : HasForbiddenPath 7789 := by
  have hres : (2 : ZMod 498497) ^ 62312 = 498496 := by reduce_mod_char
  have hsign : (498496 : ZMod 498497) = -1 := by decide +kernel
  have hmod : (2 : ZMod 498497) ^ (8 * 7789) = -1 := hres.trans hsign
  refine ⟨498497, 7, by norm_num, by decide, by decide, binary_dvd_of_zmod hmod, ?_, ?_⟩
  ·
    refine PrimePath.next (q := 7) (by norm_num) (by decide) (by decide +kernel) ?_
    exact PrimePath.stay 7
  · decide +kernel

#print axioms excludes_7789

theorem excludes_5857 : HasForbiddenPath 5857 := by
  have hres : (2 : ZMod 562273) ^ 46856 = 562272 := by reduce_mod_char
  have hsign : (562272 : ZMod 562273) = -1 := by decide +kernel
  have hmod : (2 : ZMod 562273) ^ (8 * 5857) = -1 := hres.trans hsign
  refine ⟨562273, 7, by norm_num, by decide, by decide, binary_dvd_of_zmod hmod, ?_, ?_⟩
  ·
    refine PrimePath.next (q := 41) (by norm_num) (by decide) (by decide +kernel) ?_
    refine PrimePath.next (q := 7) (by norm_num) (by decide) (by decide +kernel) ?_
    exact PrimePath.stay 7
  · decide +kernel

#print axioms excludes_5857

theorem excludes_6247 : HasForbiddenPath 6247 := by
  have hres : (2 : ZMod 599713) ^ 49976 = 599712 := by reduce_mod_char
  have hsign : (599712 : ZMod 599713) = -1 := by decide +kernel
  have hmod : (2 : ZMod 599713) ^ (8 * 6247) = -1 := hres.trans hsign
  refine ⟨599713, 7, by norm_num, by decide, by decide, binary_dvd_of_zmod hmod, ?_, ?_⟩
  ·
    refine PrimePath.next (q := 299857) (by norm_num) (by decide) (by decide +kernel) ?_
    refine PrimePath.next (q := 13) (by norm_num) (by decide) (by decide +kernel) ?_
    refine PrimePath.next (q := 7) (by norm_num) (by decide) (by decide +kernel) ?_
    exact PrimePath.stay 7
  · decide +kernel

#print axioms excludes_6247

theorem excludes_9817 : HasForbiddenPath 9817 := by
  have hres : (2 : ZMod 628289) ^ 78536 = 628288 := by reduce_mod_char
  have hsign : (628288 : ZMod 628289) = -1 := by decide +kernel
  have hmod : (2 : ZMod 628289) ^ (8 * 9817) = -1 := hres.trans hsign
  refine ⟨628289, 7, by norm_num, by decide, by decide, binary_dvd_of_zmod hmod, ?_, ?_⟩
  ·
    refine PrimePath.next (q := 13) (by norm_num) (by decide) (by decide +kernel) ?_
    refine PrimePath.next (q := 7) (by norm_num) (by decide) (by decide +kernel) ?_
    exact PrimePath.stay 7
  · decide +kernel

#print axioms excludes_9817

theorem excludes_6841 : HasForbiddenPath 6841 := by
  have hres : (2 : ZMod 656737) ^ 54728 = 656736 := by reduce_mod_char
  have hsign : (656736 : ZMod 656737) = -1 := by decide +kernel
  have hmod : (2 : ZMod 656737) ^ (8 * 6841) = -1 := hres.trans hsign
  refine ⟨656737, 7, by norm_num, by decide, by decide, binary_dvd_of_zmod hmod, ?_, ?_⟩
  ·
    refine PrimePath.next (q := 41) (by norm_num) (by decide) (by decide +kernel) ?_
    refine PrimePath.next (q := 7) (by norm_num) (by decide) (by decide +kernel) ?_
    exact PrimePath.stay 7
  · decide +kernel

#print axioms excludes_6841

theorem excludes_10267 : HasForbiddenPath 10267 := by
  have hres : (2 : ZMod 657089) ^ 82136 = 657088 := by reduce_mod_char
  have hsign : (657088 : ZMod 657089) = -1 := by decide +kernel
  have hmod : (2 : ZMod 657089) ^ (8 * 10267) = -1 := hres.trans hsign
  refine ⟨657089, 7, by norm_num, by decide, by decide, binary_dvd_of_zmod hmod, ?_, ?_⟩
  ·
    refine PrimePath.next (q := 7) (by norm_num) (by decide) (by decide +kernel) ?_
    exact PrimePath.stay 7
  · decide +kernel

#print axioms excludes_10267

theorem excludes_7057 : HasForbiddenPath 7057 := by
  have hres : (2 : ZMod 677473) ^ 56456 = 677472 := by reduce_mod_char
  have hsign : (677472 : ZMod 677473) = -1 := by decide +kernel
  have hmod : (2 : ZMod 677473) ^ (8 * 7057) = -1 := hres.trans hsign
  refine ⟨677473, 7, by norm_num, by decide, by decide, binary_dvd_of_zmod hmod, ?_, ?_⟩
  ·
    refine PrimePath.next (q := 7) (by norm_num) (by decide) (by decide +kernel) ?_
    exact PrimePath.stay 7
  · decide +kernel

#print axioms excludes_7057

theorem excludes_7873 : HasForbiddenPath 7873 := by
  have hres : (2 : ZMod 755809) ^ 62984 = 755808 := by reduce_mod_char
  have hsign : (755808 : ZMod 755809) = -1 := by decide +kernel
  have hmod : (2 : ZMod 755809) ^ (8 * 7873) = -1 := hres.trans hsign
  refine ⟨755809, 11, by norm_num, by decide, by decide, binary_dvd_of_zmod hmod, ?_, ?_⟩
  ·
    refine PrimePath.next (q := 11) (by norm_num) (by decide) (by decide +kernel) ?_
    exact PrimePath.stay 11
  · decide +kernel

#print axioms excludes_7873

theorem excludes_8563 : HasForbiddenPath 8563 := by
  have hres : (2 : ZMod 822049) ^ 68504 = 822048 := by reduce_mod_char
  have hsign : (822048 : ZMod 822049) = -1 := by decide +kernel
  have hmod : (2 : ZMod 822049) ^ (8 * 8563) = -1 := hres.trans hsign
  refine ⟨822049, 7, by norm_num, by decide, by decide, binary_dvd_of_zmod hmod, ?_, ?_⟩
  ·
    refine PrimePath.next (q := 41) (by norm_num) (by decide) (by decide +kernel) ?_
    refine PrimePath.next (q := 7) (by norm_num) (by decide) (by decide +kernel) ?_
    exact PrimePath.stay 7
  · decide +kernel

#print axioms excludes_8563

theorem excludes_5407 : HasForbiddenPath 5407 := by
  have hres : (2 : ZMod 865121) ^ 43256 = 865120 := by reduce_mod_char
  have hsign : (865120 : ZMod 865121) = -1 := by decide +kernel
  have hmod : (2 : ZMod 865121) ^ (8 * 5407) = -1 := hres.trans hsign
  refine ⟨865121, 11, by norm_num, by decide, by decide, binary_dvd_of_zmod hmod, ?_, ?_⟩
  ·
    refine PrimePath.next (q := 6269) (by norm_num) (by decide) (by decide +kernel) ?_
    refine PrimePath.next (q := 11) (by norm_num) (by decide) (by decide +kernel) ?_
    exact PrimePath.stay 11
  · decide +kernel

#print axioms excludes_5407

end Erdos1052EightPrime

import CertifiedPrimes
import WitnessCertificate

/-! Generated endpoint and bounded-neighborhood certificates for Erdős 396. -/
namespace Erdos396Eighteen
open Erdos396Witness (Entry carryCount)
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

def endpoint : ℕ := 70020105129170771310930252

private theorem prime_of_contains {p : ℕ} (h : checkedPrimes.contains p=true) : p.Prime :=
  prime_from_list (by simpa only [List.contains_eq_mem,decide_eq_true_eq] using h)

def factorRows : List (ℕ × List (ℕ × ℕ)) :=
  [(0, [(2, 2), (3, 1), (347, 1), (11489, 1), (11461433, 1), (127699997339, 1)]), (1, [(29, 1), (137, 1), (2579517293, 1), (6832281470059, 1)]),
   (2, [(2, 1), (5, 3), (7, 1), (51383, 1), (2279447, 1), (341614073503, 1)]), (3, [(3, 3), (11, 1), (19, 1), (4201, 1), (41023, 1), (144103, 1), (499642747, 1)]),
   (4, [(2, 3), (89, 1), (6481, 1), (4036171, 1), (3759509492579, 1)]), (5, [(829, 1), (7129, 1), (390809, 1), (1051277, 1), (28837519, 1)]),
   (6, [(2, 1), (3, 1), (13, 1), (379, 1), (40639, 1), (56040433, 1), (1040026609, 1)]), (7, [(5, 1), (127, 1), (150077, 1), (4814779, 1), (152601406289, 1)]),
   (8, [(2, 2), (107, 1), (12583, 1), (95717, 1), (667103, 1), (203616431, 1)]), (9, [(3, 1), (7, 1), (140729, 1), (4205234533, 1), (5634166019, 1)]),
   (10, [(2, 1), (163, 1), (1373, 1), (10301, 1), (31055489, 1), (489009011, 1)]), (11, [(41, 1), (191, 1), (5503, 1), (22907, 1), (53309, 1), (1330568599, 1)]),
   (12, [(2, 6), (3, 2), (5, 1), (35083, 1), (184157, 1), (3763096156583, 1)]), (13, [(71, 1), (79, 1), (8963, 1), (407707, 1), (3416140735031, 1)]),
   (14, [(2, 1), (11, 1), (151, 1), (157, 1), (5009, 1), (9531773, 1), (2811892771, 1)]), (15, [(3, 1), (563, 1), (5351, 1), (1183993, 1), (6543483673931, 1)]),
   (16, [(2, 2), (7, 1), (17, 1), (23, 1), (293, 1), (227719, 1), (230203, 1), (416399407, 1)]), (17, [(5, 1), (43, 2), (47, 1), (15754457, 1), (10228561149857, 1)])]

theorem row_factorizations (row : ℕ × List (ℕ × ℕ)) (h : row ∈ factorRows) :
    (row.2.map fun v => v.1^v.2).prod = endpoint-row.1 ∧ ∀ f∈row.2,f.1.Prime := by
  have certificate : factorRows.all (fun r =>
      decide ((r.2.map fun v => v.1^v.2).prod = endpoint-r.1) &&
      r.2.all (fun f => checkedPrimes.contains f.1)) = true := by decide +kernel
  obtain ⟨eq, primeTests⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp certificate row h)
  refine ⟨of_decide_eq_true eq,?_⟩
  intro f hf
  apply prime_of_contains
  exact List.all_eq_true.mp primeTests f hf

def measurements : List (Entry × ℕ) :=
  [((⟨2,19,87⟩ : Entry),43), ((⟨3,9,55⟩ : Entry),30), ((⟨5,6,38⟩ : Entry),16),
   ((⟨7,3,31⟩ : Entry),10), ((⟨11,2,26⟩ : Entry),13), ((⟨13,1,24⟩ : Entry),13),
   ((⟨17,1,22⟩ : Entry),9), ((⟨19,1,21⟩ : Entry),9), ((⟨23,1,20⟩ : Entry),9),
   ((⟨29,1,18⟩ : Entry),10), ((⟨41,1,17⟩ : Entry),5), ((⟨43,2,17⟩ : Entry),5),
   ((⟨47,1,16⟩ : Entry),8), ((⟨71,1,15⟩ : Entry),8), ((⟨79,1,14⟩ : Entry),9),
   ((⟨89,1,14⟩ : Entry),8), ((⟨107,1,13⟩ : Entry),7), ((⟨127,1,13⟩ : Entry),3),
   ((⟨137,1,13⟩ : Entry),7), ((⟨151,1,12⟩ : Entry),3), ((⟨157,1,12⟩ : Entry),2),
   ((⟨163,1,12⟩ : Entry),5), ((⟨191,1,12⟩ : Entry),4), ((⟨293,1,11⟩ : Entry),2),
   ((⟨347,1,11⟩ : Entry),4), ((⟨379,1,11⟩ : Entry),4), ((⟨563,1,10⟩ : Entry),2),
   ((⟨829,1,9⟩ : Entry),6), ((⟨1373,1,9⟩ : Entry),4), ((⟨4201,1,8⟩ : Entry),1),
   ((⟨5009,1,8⟩ : Entry),3), ((⟨5351,1,8⟩ : Entry),4), ((⟨5503,1,7⟩ : Entry),3),
   ((⟨6481,1,7⟩ : Entry),2), ((⟨7129,1,7⟩ : Entry),3), ((⟨8963,1,7⟩ : Entry),2),
   ((⟨10301,1,7⟩ : Entry),2), ((⟨11489,1,7⟩ : Entry),2), ((⟨12583,1,7⟩ : Entry),3),
   ((⟨22907,1,6⟩ : Entry),3), ((⟨35083,1,6⟩ : Entry),1), ((⟨40639,1,6⟩ : Entry),2),
   ((⟨41023,1,6⟩ : Entry),4), ((⟨51383,1,6⟩ : Entry),2), ((⟨53309,1,6⟩ : Entry),1),
   ((⟨95717,1,6⟩ : Entry),4), ((⟨140729,1,6⟩ : Entry),3), ((⟨144103,1,6⟩ : Entry),2),
   ((⟨150077,1,6⟩ : Entry),2), ((⟨184157,1,5⟩ : Entry),1), ((⟨227719,1,5⟩ : Entry),1),
   ((⟨230203,1,5⟩ : Entry),1), ((⟨390809,1,5⟩ : Entry),3), ((⟨407707,1,5⟩ : Entry),2),
   ((⟨667103,1,5⟩ : Entry),1), ((⟨1051277,1,5⟩ : Entry),2), ((⟨1183993,1,5⟩ : Entry),2),
   ((⟨2279447,1,5⟩ : Entry),2), ((⟨4036171,1,4⟩ : Entry),2), ((⟨4814779,1,4⟩ : Entry),1),
   ((⟨9531773,1,4⟩ : Entry),1), ((⟨11461433,1,4⟩ : Entry),1), ((⟨15754457,1,4⟩ : Entry),1),
   ((⟨28837519,1,4⟩ : Entry),1), ((⟨31055489,1,4⟩ : Entry),2), ((⟨56040433,1,4⟩ : Entry),1),
   ((⟨203616431,1,4⟩ : Entry),1), ((⟨416399407,1,4⟩ : Entry),1), ((⟨489009011,1,4⟩ : Entry),1),
   ((⟨499642747,1,4⟩ : Entry),1), ((⟨1040026609,1,3⟩ : Entry),1), ((⟨1330568599,1,3⟩ : Entry),1),
   ((⟨2579517293,1,3⟩ : Entry),1), ((⟨2811892771,1,3⟩ : Entry),1), ((⟨4205234533,1,3⟩ : Entry),1),
   ((⟨5634166019,1,3⟩ : Entry),1), ((⟨127699997339,1,3⟩ : Entry),1), ((⟨152601406289,1,3⟩ : Entry),1),
   ((⟨341614073503,1,3⟩ : Entry),1), ((⟨3416140735031,1,3⟩ : Entry),1), ((⟨3759509492579,1,3⟩ : Entry),1),
   ((⟨3763096156583,1,3⟩ : Entry),1), ((⟨6543483673931,1,3⟩ : Entry),1), ((⟨6832281470059,1,3⟩ : Entry),1),
   ((⟨10228561149857,1,3⟩ : Entry),1)]

theorem measured_valuations (row : Entry × ℕ) (h : row∈measurements) :
    row.1.prime.Prime ∧ endpoint+endpoint<row.1.prime^row.1.cutoff ∧
      row.1.exponent≤row.2 ∧ carryCount row.1.prime endpoint row.1.cutoff = row.2 := by
  have check : measurements.all (fun r =>
    checkedPrimes.contains r.1.prime &&
    decide (endpoint+endpoint<r.1.prime^r.1.cutoff ∧ r.1.exponent≤r.2 ∧
      carryCount r.1.prime endpoint r.1.cutoff = r.2)) = true := by decide +kernel
  obtain ⟨p,rest⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp check row h)
  exact ⟨prime_of_contains p,of_decide_eq_true rest⟩

theorem witness_eighteen : endpoint.descFactorial 18 ∣ endpoint.centralBinom := by
  refine Erdos396Witness.verify (by decide +kernel) (measurements.map Prod.fst)
    (by decide +kernel) (by decide +kernel) ?_
  intro e mem
  obtain ⟨r,h,rfl⟩ := List.mem_map.mp mem
  obtain ⟨p,up,low,eq⟩ := measured_valuations r h
  exact ⟨p,up,by rwa [eq]⟩

theorem all_through_seventeen (k : ℕ) (hk : k≤17) :
    ∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom := by
  refine ⟨endpoint,?_⟩
  exact (Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial (m := 18)
    (by omega : k+1≤18))).trans witness_eighteen

private theorem failure {n : ℕ} (e : Entry) (n0 : 0<n) (p : e.prime.Prime)
    (dvd : e.power ∣ n.descFactorial 19)
    (bound : n+n<e.prime^e.cutoff) (lacking : carryCount e.prime n e.cutoff<e.exponent) :
    ¬ n.descFactorial 19 ∣ n.centralBinom := by
  intro h
  exact (not_le_of_gt lacking)
    ((Erdos396Witness.power_dvd_central_iff n0 p bound).mp (dvd.trans h))

theorem immediate_left_fails :
    ¬ endpoint.descFactorial 19 ∣ endpoint.centralBinom :=
  failure ⟨7789946459403533897,1,2⟩ (by decide +kernel) prime_7789946459403533897
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem immediate_right_fails :
    ¬ (endpoint+1).descFactorial 19 ∣ (endpoint+1).centralBinom :=
  failure ⟨173808565282829,1,2⟩ (by decide +kernel) prime_173808565282829
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def blockers : List (ℕ × Entry) :=
  [(70020105129170771310930220, (⟨34965199,1,4⟩ : Entry)), (70020105129170771310930221, (⟨34965199,1,4⟩ : Entry)),
   (70020105129170771310930222, (⟨34965199,1,4⟩ : Entry)), (70020105129170771310930223, (⟨34965199,1,4⟩ : Entry)),
   (70020105129170771310930224, (⟨34965199,1,4⟩ : Entry)), (70020105129170771310930225, (⟨2549,1,8⟩ : Entry)),
   (70020105129170771310930226, (⟨2549,1,8⟩ : Entry)), (70020105129170771310930227, (⟨2549,1,8⟩ : Entry)),
   (70020105129170771310930228, (⟨2549,1,8⟩ : Entry)), (70020105129170771310930229, (⟨2549,1,8⟩ : Entry)),
   (70020105129170771310930230, (⟨2549,1,8⟩ : Entry)), (70020105129170771310930231, (⟨2549,1,8⟩ : Entry)),
   (70020105129170771310930232, (⟨2549,1,8⟩ : Entry)), (70020105129170771310930233, (⟨2549,1,8⟩ : Entry)),
   (70020105129170771310930234, (⟨2549,1,8⟩ : Entry)), (70020105129170771310930235, (⟨2549,1,8⟩ : Entry)),
   (70020105129170771310930236, (⟨2549,1,8⟩ : Entry)), (70020105129170771310930237, (⟨2549,1,8⟩ : Entry)),
   (70020105129170771310930238, (⟨2549,1,8⟩ : Entry)), (70020105129170771310930239, (⟨2549,1,8⟩ : Entry)),
   (70020105129170771310930240, (⟨2549,1,8⟩ : Entry)), (70020105129170771310930241, (⟨2549,1,8⟩ : Entry)),
   (70020105129170771310930242, (⟨2549,1,8⟩ : Entry)), (70020105129170771310930243, (⟨2549,1,8⟩ : Entry)),
   (70020105129170771310930244, (⟨7789946459403533897,1,2⟩ : Entry)), (70020105129170771310930245, (⟨7789946459403533897,1,2⟩ : Entry)),
   (70020105129170771310930246, (⟨7789946459403533897,1,2⟩ : Entry)), (70020105129170771310930247, (⟨7789946459403533897,1,2⟩ : Entry)),
   (70020105129170771310930248, (⟨7789946459403533897,1,2⟩ : Entry)), (70020105129170771310930249, (⟨7789946459403533897,1,2⟩ : Entry)),
   (70020105129170771310930250, (⟨7789946459403533897,1,2⟩ : Entry)), (70020105129170771310930251, (⟨7789946459403533897,1,2⟩ : Entry)),
   (70020105129170771310930252, (⟨7789946459403533897,1,2⟩ : Entry)), (70020105129170771310930253, (⟨173808565282829,1,2⟩ : Entry)),
   (70020105129170771310930254, (⟨173808565282829,1,2⟩ : Entry)), (70020105129170771310930255, (⟨32609,1,6⟩ : Entry)),
   (70020105129170771310930256, (⟨32609,1,6⟩ : Entry)), (70020105129170771310930257, (⟨32609,1,6⟩ : Entry)),
   (70020105129170771310930258, (⟨32609,1,6⟩ : Entry)), (70020105129170771310930259, (⟨32609,1,6⟩ : Entry)),
   (70020105129170771310930260, (⟨32609,1,6⟩ : Entry)), (70020105129170771310930261, (⟨32609,1,6⟩ : Entry)),
   (70020105129170771310930262, (⟨32609,1,6⟩ : Entry)), (70020105129170771310930263, (⟨32609,1,6⟩ : Entry)),
   (70020105129170771310930264, (⟨32609,1,6⟩ : Entry)), (70020105129170771310930265, (⟨32609,1,6⟩ : Entry)),
   (70020105129170771310930266, (⟨32609,1,6⟩ : Entry)), (70020105129170771310930267, (⟨32609,1,6⟩ : Entry)),
   (70020105129170771310930268, (⟨32609,1,6⟩ : Entry)), (70020105129170771310930269, (⟨32609,1,6⟩ : Entry)),
   (70020105129170771310930270, (⟨32609,1,6⟩ : Entry)), (70020105129170771310930271, (⟨32609,1,6⟩ : Entry)),
   (70020105129170771310930272, (⟨32609,1,6⟩ : Entry)), (70020105129170771310930273, (⟨32609,1,6⟩ : Entry)),
   (70020105129170771310930274, (⟨719852377,1,3⟩ : Entry)), (70020105129170771310930275, (⟨719852377,1,3⟩ : Entry)),
   (70020105129170771310930276, (⟨719852377,1,3⟩ : Entry)), (70020105129170771310930277, (⟨719852377,1,3⟩ : Entry)),
   (70020105129170771310930278, (⟨719852377,1,3⟩ : Entry)), (70020105129170771310930279, (⟨719852377,1,3⟩ : Entry)),
   (70020105129170771310930280, (⟨719852377,1,3⟩ : Entry)), (70020105129170771310930281, (⟨719852377,1,3⟩ : Entry)),
   (70020105129170771310930282, (⟨719852377,1,3⟩ : Entry)), (70020105129170771310930283, (⟨719852377,1,3⟩ : Entry)),
   (70020105129170771310930284, (⟨719852377,1,3⟩ : Entry))]

theorem neighborhood_fails {n : ℕ}
    (lo : 70020105129170771310930220≤n) (hi : n≤70020105129170771310930284) :
    ¬ n.descFactorial 19 ∣ n.centralBinom := by
  have coverage : blockers.map Prod.fst =
      (List.range 65).map (fun j => 70020105129170771310930220+j) := by decide +kernel
  have nmem : n∈blockers.map Prod.fst := by
    rw [coverage]
    exact List.mem_map.mpr ⟨n-70020105129170771310930220,List.mem_range.mpr (by omega),by omega⟩
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp nmem
  have blocked : blockers.all (fun row =>
    checkedPrimes.contains row.2.prime &&
    decide (0<row.1 ∧ row.2.power ∣ row.1.descFactorial 19 ∧
      row.1+row.1 < row.2.prime^row.2.cutoff ∧
      carryCount row.2.prime row.1 row.2.cutoff<row.2.exponent)) = true := by decide +kernel
  obtain ⟨p,checks⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp blocked r hr)
  obtain ⟨n0,dvd,up,small⟩ := of_decide_eq_true checks
  exact eq ▸ failure r.2 n0 (prime_of_contains p) dvd up small

end Erdos396Eighteen

#print axioms Erdos396Eighteen.row_factorizations
#print axioms Erdos396Eighteen.measured_valuations
#print axioms Erdos396Eighteen.witness_eighteen
#print axioms Erdos396Eighteen.all_through_seventeen
#print axioms Erdos396Eighteen.immediate_left_fails
#print axioms Erdos396Eighteen.immediate_right_fails
#print axioms Erdos396Eighteen.neighborhood_fails

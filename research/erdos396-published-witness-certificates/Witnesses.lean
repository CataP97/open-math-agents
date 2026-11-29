import WitnessCertificate

/-! Explicit witnesses for the published A375077 endpoints. -/

namespace Erdos396Witness

theorem witness_0 : (1 : ℕ).descFactorial 1 ∣ (1 : ℕ).centralBinom := by
  decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem witness_1 : (2 : ℕ).descFactorial 2 ∣ (2 : ℕ).centralBinom := by
  refine verify (by decide)
    [⟨2, 1, 3⟩] (by decide +kernel) (by decide +kernel) ?_
  intro entry h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem witness_2 : (2480 : ℕ).descFactorial 3 ∣ (2480 : ℕ).centralBinom := by
  refine verify (by decide)
    [⟨2, 5, 13⟩, ⟨3, 1, 8⟩, ⟨5, 1, 6⟩, ⟨7, 1, 5⟩, ⟨31, 1, 3⟩,
     ⟨37, 1, 3⟩, ⟨59, 1, 3⟩, ⟨67, 1, 3⟩] (by decide +kernel) (by decide +kernel) ?_
  intro entry h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem witness_3 : (8178 : ℕ).descFactorial 4 ∣ (8178 : ℕ).centralBinom := by
  refine verify (by decide)
    [⟨2, 5, 14⟩, ⟨3, 2, 9⟩, ⟨5, 2, 7⟩, ⟨7, 1, 5⟩, ⟨13, 1, 4⟩,
     ⟨17, 1, 4⟩, ⟨29, 1, 3⟩, ⟨37, 1, 3⟩, ⟨47, 1, 3⟩, ⟨73, 1, 3⟩,
     ⟨109, 1, 3⟩] (by decide +kernel) (by decide +kernel) ?_
  intro entry h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem witness_4 : (45153 : ℕ).descFactorial 5 ∣ (45153 : ℕ).centralBinom := by
  refine verify (by decide)
    [⟨2, 6, 17⟩, ⟨3, 3, 11⟩, ⟨5, 2, 8⟩, ⟨7, 1, 6⟩, ⟨13, 1, 5⟩,
     ⟨17, 1, 5⟩, ⟨23, 1, 4⟩, ⟨29, 1, 4⟩, ⟨43, 1, 4⟩, ⟨83, 1, 3⟩,
     ⟨151, 1, 3⟩, ⟨163, 1, 3⟩, ⟨173, 1, 3⟩, ⟨277, 1, 3⟩] (by decide +kernel) (by decide +kernel) ?_
  intro entry h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem witness_5 : (3648841 : ℕ).descFactorial 6 ∣ (3648841 : ℕ).centralBinom := by
  refine verify (by decide)
    [⟨2, 6, 23⟩, ⟨3, 2, 15⟩, ⟨5, 1, 10⟩, ⟨7, 1, 9⟩, ⟨13, 1, 7⟩,
     ⟨19, 1, 6⟩, ⟨29, 1, 5⟩, ⟨41, 1, 5⟩, ⟨53, 1, 4⟩, ⟨61, 1, 4⟩,
     ⟨127, 1, 4⟩, ⟨157, 1, 4⟩, ⟨383, 1, 3⟩, ⟨1171, 1, 3⟩, ⟨1187, 1, 3⟩,
     ⟨1361, 1, 3⟩, ⟨1427, 1, 3⟩, ⟨2339, 1, 3⟩, ⟨2557, 1, 3⟩] (by decide +kernel) (by decide +kernel) ?_
  intro entry h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem witness_6 : (7979090 : ℕ).descFactorial 7 ∣ (7979090 : ℕ).centralBinom := by
  refine verify (by decide)
    [⟨2, 8, 24⟩, ⟨3, 3, 16⟩, ⟨5, 2, 11⟩, ⟨7, 1, 9⟩, ⟨13, 1, 7⟩,
     ⟨17, 1, 6⟩, ⟨19, 1, 6⟩, ⟨29, 1, 5⟩, ⟨31, 1, 5⟩, ⟨37, 1, 5⟩,
     ⟨233, 1, 4⟩, ⟨331, 1, 3⟩, ⟨379, 1, 3⟩, ⟨503, 1, 3⟩, ⟨509, 1, 3⟩,
     ⟨547, 1, 3⟩, ⟨569, 1, 3⟩, ⟨673, 1, 3⟩, ⟨709, 1, 3⟩, ⟨761, 1, 3⟩,
     ⟨3677, 1, 3⟩, ⟨3919, 1, 3⟩] (by decide +kernel) (by decide +kernel) ?_
  intro entry h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem witness_7 : (101130029 : ℕ).descFactorial 8 ∣ (101130029 : ℕ).centralBinom := by
  refine verify (by decide)
    [⟨2, 7, 28⟩, ⟨3, 2, 18⟩, ⟨5, 2, 12⟩, ⟨7, 3, 10⟩, ⟨11, 1, 8⟩,
     ⟨13, 1, 8⟩, ⟨17, 1, 7⟩, ⟨19, 1, 7⟩, ⟨31, 1, 6⟩, ⟨37, 1, 6⟩,
     ⟨41, 1, 6⟩, ⟨43, 1, 6⟩, ⟨83, 1, 5⟩, ⟨113, 1, 5⟩, ⟨149, 1, 4⟩,
     ⟨167, 1, 4⟩, ⟨347, 1, 4⟩, ⟨1039, 1, 3⟩, ⟨1187, 1, 3⟩, ⟨1597, 1, 3⟩,
     ⟨1657, 1, 3⟩, ⟨2543, 1, 3⟩, ⟨3259, 1, 3⟩, ⟨5113, 1, 3⟩, ⟨6047, 1, 3⟩,
     ⟨12433, 1, 3⟩, ⟨14083, 1, 3⟩] (by decide +kernel) (by decide +kernel) ?_
  intro entry h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem witness_8 : (339949252 : ℕ).descFactorial 9 ∣ (339949252 : ℕ).centralBinom := by
  refine verify (by decide)
    [⟨2, 12, 30⟩, ⟨3, 5, 19⟩, ⟨5, 4, 13⟩, ⟨7, 1, 11⟩, ⟨11, 1, 9⟩,
     ⟨13, 2, 8⟩, ⟨23, 1, 7⟩, ⟨29, 1, 7⟩, ⟨41, 1, 6⟩, ⟨73, 1, 5⟩,
     ⟨79, 1, 5⟩, ⟨191, 1, 4⟩, ⟨331, 1, 4⟩, ⟨491, 1, 4⟩, ⟨541, 1, 4⟩,
     ⟨701, 1, 4⟩, ⟨743, 1, 4⟩, ⟨859, 1, 4⟩, ⟨1279, 1, 3⟩, ⟨1583, 1, 3⟩,
     ⟨2383, 1, 3⟩, ⟨2539, 1, 3⟩, ⟨4127, 1, 3⟩, ⟨5417, 1, 3⟩, ⟨6247, 1, 3⟩,
     ⟨6997, 1, 3⟩, ⟨20593, 1, 3⟩, ⟨25643, 1, 3⟩] (by decide +kernel) (by decide +kernel) ?_
  intro entry h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem witness_9 : (1019547844 : ℕ).descFactorial 10 ∣ (1019547844 : ℕ).centralBinom := by
  refine verify (by decide)
    [⟨2, 12, 31⟩, ⟨3, 5, 20⟩, ⟨5, 2, 14⟩, ⟨7, 2, 12⟩, ⟨11, 1, 9⟩,
     ⟨13, 1, 9⟩, ⟨23, 1, 7⟩, ⟨29, 1, 7⟩, ⟨31, 1, 7⟩, ⟨37, 1, 6⟩,
     ⟨61, 1, 6⟩, ⟨67, 1, 6⟩, ⟨137, 1, 5⟩, ⟨179, 1, 5⟩, ⟨181, 1, 5⟩,
     ⟨199, 1, 5⟩, ⟨409, 1, 4⟩, ⟨557, 1, 4⟩, ⟨653, 1, 4⟩, ⟨751, 1, 4⟩,
     ⟨811, 1, 4⟩, ⟨1039, 1, 4⟩, ⟨1217, 1, 4⟩, ⟨1223, 1, 4⟩, ⟨2731, 1, 3⟩,
     ⟨2741, 1, 3⟩, ⟨13127, 1, 3⟩, ⟨15013, 1, 3⟩, ⟨18839, 1, 3⟩, ⟨19417, 1, 3⟩,
     ⟨22637, 1, 3⟩, ⟨34259, 1, 3⟩, ⟨42979, 1, 3⟩] (by decide +kernel) (by decide +kernel) ?_
  intro entry h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem witness_10 : (17609764994 : ℕ).descFactorial 11 ∣ (17609764994 : ℕ).centralBinom := by
  refine verify (by decide)
    [⟨2, 15, 36⟩, ⟨3, 6, 23⟩, ⟨5, 2, 16⟩, ⟨7, 3, 13⟩, ⟨11, 1, 11⟩,
     ⟨13, 1, 10⟩, ⟨17, 1, 9⟩, ⟨19, 1, 9⟩, ⟨23, 1, 8⟩, ⟨31, 1, 8⟩,
     ⟨59, 1, 6⟩, ⟨61, 1, 6⟩, ⟨71, 1, 6⟩, ⟨89, 1, 6⟩, ⟨97, 1, 6⟩,
     ⟨109, 1, 6⟩, ⟨163, 1, 5⟩, ⟨197, 1, 5⟩, ⟨223, 1, 5⟩, ⟨283, 1, 5⟩,
     ⟨293, 1, 5⟩, ⟨307, 1, 5⟩, ⟨313, 1, 5⟩, ⟨557, 1, 4⟩, ⟨599, 1, 4⟩,
     ⟨733, 1, 4⟩, ⟨743, 1, 4⟩, ⟨1171, 1, 4⟩, ⟨3121, 1, 4⟩, ⟨8447, 1, 3⟩,
     ⟨28559, 1, 3⟩, ⟨32189, 1, 3⟩, ⟨51941, 1, 3⟩, ⟨94351, 1, 3⟩, ⟨95633, 1, 3⟩,
     ⟨97973, 1, 3⟩, ⟨101537, 1, 3⟩, ⟨148429, 1, 3⟩, ⟨152909, 1, 3⟩] (by decide +kernel) (by decide +kernel) ?_
  intro entry h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem witness_11 : (1070858041585 : ℕ).descFactorial 12 ∣ (1070858041585 : ℕ).centralBinom := by
  refine verify (by decide)
    [⟨2, 12, 41⟩, ⟨3, 5, 26⟩, ⟨5, 4, 18⟩, ⟨7, 2, 15⟩, ⟨11, 1, 12⟩,
     ⟨13, 1, 12⟩, ⟨17, 1, 11⟩, ⟨19, 1, 10⟩, ⟨23, 1, 10⟩, ⟨29, 1, 9⟩,
     ⟨31, 1, 9⟩, ⟨37, 1, 8⟩, ⟨41, 1, 8⟩, ⟨53, 1, 8⟩, ⟨59, 1, 7⟩,
     ⟨61, 1, 7⟩, ⟨113, 1, 7⟩, ⟨131, 1, 6⟩, ⟨149, 1, 6⟩, ⟨233, 1, 6⟩,
     ⟨433, 1, 5⟩, ⟨691, 1, 5⟩, ⟨937, 1, 5⟩, ⟨1319, 1, 4⟩, ⟨3779, 1, 4⟩,
     ⟨3967, 1, 4⟩, ⟨6703, 1, 4⟩, ⟨7927, 1, 4⟩, ⟨8663, 1, 4⟩, ⟨8929, 1, 4⟩,
     ⟨13613, 1, 3⟩, ⟨17789, 1, 3⟩, ⟨19079, 1, 3⟩, ⟨19457, 1, 3⟩, ⟨19727, 1, 3⟩,
     ⟨24421, 1, 3⟩, ⟨30757, 1, 3⟩, ⟨42397, 1, 3⟩, ⟨44293, 1, 3⟩, ⟨74507, 1, 3⟩,
     ⟨304301, 1, 3⟩, ⟨433229, 1, 3⟩, ⟨530711, 1, 3⟩, ⟨1323997, 1, 3⟩, ⟨1335371, 1, 3⟩] (by decide +kernel) (by decide +kernel) ?_
  intro entry h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem witness_12 : (5048891644646 : ℕ).descFactorial 13 ∣ (5048891644646 : ℕ).centralBinom := by
  refine verify (by decide)
    [⟨2, 13, 44⟩, ⟨3, 6, 28⟩, ⟨5, 3, 19⟩, ⟨7, 2, 16⟩, ⟨11, 1, 13⟩,
     ⟨13, 2, 12⟩, ⟨17, 1, 11⟩, ⟨23, 1, 10⟩, ⟨29, 1, 9⟩, ⟨43, 1, 8⟩,
     ⟨59, 1, 8⟩, ⟨61, 1, 8⟩, ⟨67, 1, 8⟩, ⟨83, 2, 7⟩, ⟨103, 1, 7⟩,
     ⟨127, 1, 7⟩, ⟨229, 1, 6⟩, ⟨281, 1, 6⟩, ⟨491, 1, 5⟩, ⟨631, 1, 5⟩,
     ⟨743, 1, 5⟩, ⟨857, 1, 5⟩, ⟨937, 1, 5⟩, ⟨1229, 1, 5⟩, ⟨1669, 1, 5⟩,
     ⟨1747, 1, 5⟩, ⟨2399, 1, 4⟩, ⟨3209, 1, 4⟩, ⟨3449, 1, 4⟩, ⟨3557, 1, 4⟩,
     ⟨4451, 1, 4⟩, ⟨6197, 1, 4⟩, ⟨13697, 1, 4⟩, ⟨23159, 1, 3⟩, ⟨73721, 1, 3⟩,
     ⟨98669, 1, 3⟩, ⟨100927, 1, 3⟩, ⟨171559, 1, 3⟩, ⟨339613, 1, 3⟩, ⟨393727, 1, 3⟩,
     ⟨481847, 1, 3⟩, ⟨506047, 1, 3⟩, ⟨801019, 1, 3⟩, ⟨1175767, 1, 3⟩, ⟨1802797, 1, 3⟩,
     ⟨2484379, 1, 3⟩, ⟨3151543, 1, 3⟩] (by decide +kernel) (by decide +kernel) ?_
  intro entry h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem witness_13 : (18253129921842 : ℕ).descFactorial 14 ∣ (18253129921842 : ℕ).centralBinom := by
  refine verify (by decide)
    [⟨2, 13, 46⟩, ⟨3, 8, 29⟩, ⟨5, 3, 20⟩, ⟨7, 2, 17⟩, ⟨11, 2, 14⟩,
     ⟨13, 2, 13⟩, ⟨17, 1, 12⟩, ⟨19, 1, 11⟩, ⟨31, 1, 10⟩, ⟨43, 1, 9⟩,
     ⟨47, 1, 9⟩, ⟨59, 1, 8⟩, ⟨83, 1, 8⟩, ⟨101, 1, 7⟩, ⟨103, 1, 7⟩,
     ⟨199, 1, 6⟩, ⟨347, 1, 6⟩, ⟨601, 1, 5⟩, ⟨1453, 1, 5⟩, ⟨1759, 1, 5⟩,
     ⟨1831, 1, 5⟩, ⟨2477, 1, 4⟩, ⟨3343, 1, 4⟩, ⟨7603, 1, 4⟩, ⟨9749, 1, 4⟩,
     ⟨11833, 1, 4⟩, ⟨18217, 1, 4⟩, ⟨21283, 1, 4⟩, ⟨23059, 1, 4⟩, ⟨29017, 1, 4⟩,
     ⟨35027, 1, 3⟩, ⟨49463, 1, 3⟩, ⟨76963, 1, 3⟩, ⟨91997, 1, 3⟩, ⟨129529, 1, 3⟩,
     ⟨146581, 1, 3⟩, ⟨163027, 1, 3⟩, ⟨264071, 1, 3⟩, ⟨272971, 1, 3⟩, ⟨283211, 1, 3⟩,
     ⟨419591, 1, 3⟩, ⟨735341, 1, 3⟩, ⟨965317, 1, 3⟩, ⟨2189563, 1, 3⟩, ⟨3144157, 1, 3⟩,
     ⟨3427561, 1, 3⟩, ⟨5674507, 1, 3⟩, ⟨5805413, 1, 3⟩] (by decide +kernel) (by decide +kernel) ?_
  intro entry h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem witness_14 : (359503904702190 : ℕ).descFactorial 15 ∣ (359503904702190 : ℕ).centralBinom := by
  refine verify (by decide)
    [⟨2, 16, 50⟩, ⟨3, 11, 32⟩, ⟨5, 3, 22⟩, ⟨7, 2, 18⟩, ⟨11, 1, 15⟩,
     ⟨13, 2, 14⟩, ⟨17, 1, 13⟩, ⟨19, 1, 12⟩, ⟨23, 1, 11⟩, ⟨29, 1, 11⟩,
     ⟨59, 1, 9⟩, ⟨61, 1, 9⟩, ⟨67, 1, 9⟩, ⟨97, 1, 8⟩, ⟨157, 1, 7⟩,
     ⟨197, 1, 7⟩, ⟨241, 1, 7⟩, ⟨353, 1, 6⟩, ⟨383, 1, 6⟩, ⟨499, 1, 6⟩,
     ⟨571, 1, 6⟩, ⟨677, 1, 6⟩, ⟨859, 1, 6⟩, ⟨1487, 1, 5⟩, ⟨1861, 1, 5⟩,
     ⟨1933, 1, 5⟩, ⟨1951, 1, 5⟩, ⟨2351, 1, 5⟩, ⟨2383, 1, 5⟩, ⟨2953, 1, 5⟩,
     ⟨5279, 1, 4⟩, ⟨7927, 1, 4⟩, ⟨10597, 1, 4⟩, ⟨23677, 1, 4⟩, ⟨25073, 1, 4⟩,
     ⟨26297, 1, 4⟩, ⟨35461, 1, 4⟩, ⟨50551, 1, 4⟩, ⟨61667, 1, 4⟩, ⟨67411, 1, 4⟩,
     ⟨74929, 1, 4⟩, ⟨75641, 1, 4⟩, ⟨116819, 1, 3⟩, ⟨141917, 1, 3⟩, ⟨735431, 1, 3⟩,
     ⟨883483, 1, 3⟩, ⟨1384619, 1, 3⟩, ⟨1515571, 1, 3⟩, ⟨1748239, 1, 3⟩, ⟨2268403, 1, 3⟩,
     ⟨3959303, 1, 3⟩, ⟨5293999, 1, 3⟩, ⟨7978757, 1, 3⟩, ⟨9834217, 1, 3⟩, ⟨11522971, 1, 3⟩,
     ⟨22699949, 1, 3⟩] (by decide +kernel) (by decide +kernel) ?_
  intro entry h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem witness_15 : (2394789405254721 : ℕ).descFactorial 16 ∣ (2394789405254721 : ℕ).centralBinom := by
  refine verify (by decide)
    [⟨2, 17, 53⟩, ⟨3, 11, 33⟩, ⟨5, 3, 23⟩, ⟨7, 2, 19⟩, ⟨11, 2, 16⟩,
     ⟨13, 1, 15⟩, ⟨17, 1, 13⟩, ⟨19, 1, 13⟩, ⟨29, 1, 11⟩, ⟨31, 1, 11⟩,
     ⟨37, 1, 10⟩, ⟨53, 1, 10⟩, ⟨67, 1, 9⟩, ⟨79, 1, 9⟩, ⟨163, 1, 8⟩,
     ⟨181, 1, 7⟩, ⟨233, 1, 7⟩, ⟨277, 1, 7⟩, ⟨383, 1, 7⟩, ⟨563, 1, 6⟩,
     ⟨701, 1, 6⟩, ⟨727, 1, 6⟩, ⟨929, 1, 6⟩, ⟨997, 1, 6⟩, ⟨1093, 1, 6⟩,
     ⟨1249, 1, 6⟩, ⟨1279, 1, 6⟩, ⟨1733, 1, 5⟩, ⟨1949, 1, 5⟩, ⟨2371, 1, 5⟩,
     ⟨2477, 1, 5⟩, ⟨9697, 1, 4⟩, ⟨13037, 1, 4⟩, ⟨13241, 1, 4⟩, ⟨16253, 1, 4⟩,
     ⟨21589, 1, 4⟩, ⟨25247, 1, 4⟩, ⟨54001, 1, 4⟩, ⟨66533, 1, 4⟩, ⟨70439, 1, 4⟩,
     ⟨120851, 1, 4⟩, ⟨122041, 1, 4⟩, ⟨129539, 1, 4⟩, ⟨138863, 1, 4⟩, ⟨163789, 1, 4⟩,
     ⟨212923, 1, 3⟩, ⟨295541, 1, 3⟩, ⟨324497, 1, 3⟩, ⟨342359, 1, 3⟩, ⟨369191, 1, 3⟩,
     ⟨408049, 1, 3⟩, ⟨497701, 1, 3⟩, ⟨986729, 1, 3⟩, ⟨1547719, 1, 3⟩, ⟨4437427, 1, 3⟩,
     ⟨7643663, 1, 3⟩, ⟨18943153, 1, 3⟩, ⟨19070189, 1, 3⟩, ⟨53494739, 1, 3⟩, ⟨53967973, 1, 3⟩,
     ⟨55992527, 1, 3⟩] (by decide +kernel) (by decide +kernel) ?_
  intro entry h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem witness_16 : (20021368432952099 : ℕ).descFactorial 17 ∣ (20021368432952099 : ℕ).centralBinom := by
  refine verify (by decide)
    [⟨2, 16, 56⟩, ⟨3, 9, 35⟩, ⟨5, 3, 24⟩, ⟨7, 2, 20⟩, ⟨11, 2, 16⟩,
     ⟨13, 1, 15⟩, ⟨17, 1, 14⟩, ⟨19, 1, 13⟩, ⟨23, 1, 13⟩, ⟨31, 1, 12⟩,
     ⟨37, 1, 11⟩, ⟨41, 1, 11⟩, ⟨43, 1, 11⟩, ⟨47, 1, 10⟩, ⟨53, 1, 10⟩,
     ⟨59, 1, 10⟩, ⟨61, 1, 10⟩, ⟨67, 1, 10⟩, ⟨71, 1, 9⟩, ⟨101, 1, 9⟩,
     ⟨107, 1, 9⟩, ⟨113, 1, 9⟩, ⟨137, 1, 8⟩, ⟨149, 1, 8⟩, ⟨151, 1, 8⟩,
     ⟨167, 2, 8⟩, ⟨311, 1, 7⟩, ⟨367, 1, 7⟩, ⟨379, 1, 7⟩, ⟨389, 1, 7⟩,
     ⟨439, 1, 7⟩, ⟨449, 1, 7⟩, ⟨467, 1, 7⟩, ⟨1117, 1, 6⟩, ⟨1693, 1, 6⟩,
     ⟨1741, 1, 6⟩, ⟨1873, 1, 6⟩, ⟨2531, 1, 5⟩, ⟨2707, 1, 5⟩, ⟨3203, 1, 5⟩,
     ⟨4973, 1, 5⟩, ⟨5081, 1, 5⟩, ⟨5273, 1, 5⟩, ⟨8209, 1, 5⟩, ⟨8297, 1, 5⟩,
     ⟨8521, 1, 5⟩, ⟨9199, 1, 5⟩, ⟨10663, 1, 5⟩, ⟨17959, 1, 4⟩, ⟨19433, 1, 4⟩,
     ⟨23669, 1, 4⟩, ⟨34421, 1, 4⟩, ⟨35099, 1, 4⟩, ⟨40423, 1, 4⟩, ⟨51241, 1, 4⟩,
     ⟨83921, 1, 4⟩, ⟨101833, 1, 4⟩, ⟨116747, 1, 4⟩, ⟨182107, 1, 4⟩, ⟨233837, 1, 4⟩,
     ⟨264827, 1, 4⟩, ⟨276343, 1, 4⟩, ⟨286553, 1, 4⟩, ⟨288199, 1, 4⟩, ⟨1214047, 1, 3⟩,
     ⟨1953233, 1, 3⟩, ⟨5478881, 1, 3⟩, ⟨16614043, 1, 3⟩, ⟨18334271, 1, 3⟩, ⟨20283077, 1, 3⟩,
     ⟨28476247, 1, 3⟩, ⟨43049581, 1, 3⟩, ⟨111998779, 1, 3⟩, ⟨171687979, 1, 3⟩] (by decide +kernel) (by decide +kernel) ?_
  intro entry h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩

theorem all_through_sixteen (k : ℕ) (hk : k ≤ 16) :
    ∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom := by
  refine ⟨20021368432952099, ?_⟩
  exact (Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial (m := 17)
    (by omega : k+1 ≤ 17))).trans witness_16

end Erdos396Witness

#print axioms Erdos396Witness.witness_0

#print axioms Erdos396Witness.witness_1

#print axioms Erdos396Witness.witness_2

#print axioms Erdos396Witness.witness_3

#print axioms Erdos396Witness.witness_4

#print axioms Erdos396Witness.witness_5

#print axioms Erdos396Witness.witness_6

#print axioms Erdos396Witness.witness_7

#print axioms Erdos396Witness.witness_8

#print axioms Erdos396Witness.witness_9

#print axioms Erdos396Witness.witness_10

#print axioms Erdos396Witness.witness_11

#print axioms Erdos396Witness.witness_12

#print axioms Erdos396Witness.witness_13

#print axioms Erdos396Witness.witness_14

#print axioms Erdos396Witness.witness_15

#print axioms Erdos396Witness.witness_16

#print axioms Erdos396Witness.all_through_sixteen

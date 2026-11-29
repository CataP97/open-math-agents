import AlphabetEncoding
import FourSupports
import TuplePowerBound

/-! Transfer the oriented tuple bound to actual affine lines. -/
namespace Erdos101FiniteAlphabet

open scoped Classical
open Finset Erdos101FourAlphabet

private theorem orient_parameter (a v : ℝ) {time : Fin 4 → ℝ} (ordered : StrictMono time)
    (nonzero : v ≠ 0) :
    ∃ turn : Fin 4 ≃ Fin 4, StrictMono (fun i => a + time (turn i)*v) := by
  by_cases pos : 0 < v
  · refine ⟨Equiv.refl _, ?_⟩
    intro i j ij
    change a + time i*v < a + time j*v
    linarith only [mul_lt_mul_of_pos_right (ordered ij) pos]
  have neg : v < 0 := lt_of_le_of_ne (le_of_not_gt pos) nonzero
  let rev : Fin 4 ≃ Fin 4 := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  refine ⟨rev, ?_⟩
  intro i j ij
  have reversed : time j.rev < time i.rev := ordered (Fin.rev_lt_rev.mpr ij)
  change a + time i.rev*v < a + time j.rev*v
  linarith only [mul_lt_mul_of_neg_right reversed neg]

theorem encode_four_supports {B d : ℕ} (S : Finset (Fin d → ℝ))
    (cap : ∀ j, (S.image (fun p => p j)).card ≤ B)
    (Q : Finset (Finset (Fin d → ℝ))) (sub : ∀ K ∈ Q, K ⊆ S)
    (affine : ∀ K ∈ Q, AffineFour K) :
    Q.card ≤ (orientedTuples (fun j => decodeAlphabet (B:=B) (S.image (fun p => p j)))
      (S.attach.image (encodePoint S cap))).card := by
  classical
  let value (j : Fin d) := decodeAlphabet (B:=B) (S.image (fun p => p j))
  let encoded := S.attach.image (encodePoint S cap)
  let target := orientedTuples value encoded
  have exists_word (K : Q) : ∃ q : Fin 4 → Fin d → Fin B, q ∈ target ∧
      (Finset.univ.image (fun i => fun j => value j (q i j))) = K.val := by
    obtain ⟨a,v,v_nonzero,time,ordered,marks⟩ := affine K.val K.property
    let active := (Finset.univ : Finset (Fin d)).filter (fun j => v j ≠ 0)
    have an : active.Nonempty := by
      have h : ∃ j, v j ≠ 0 := by
        by_contra! all_zero
        exact v_nonzero (funext all_zero)
      obtain ⟨j,jn⟩ := h
      exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,jn⟩⟩
    let j := active.min' an
    have jn : v j ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem active an)).2
    have before (k : Fin d) (kj : k < j) : v k = 0 := by
      by_contra kn
      have km : k ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _,kn⟩
      exact (not_lt_of_ge (Finset.min'_le active k km)) kj
    obtain ⟨turn, ascending⟩ := orient_parameter (a j) (v j) ordered jn
    let p (i : Fin 4) (k : Fin d) := a k + time (turn i)*v k
    have km (i : Fin 4) : p i ∈ K.val := (marks _).mpr ⟨turn i,rfl⟩
    have pm (i : Fin 4) : p i ∈ S := sub K.val K.property (km i)
    let q (i : Fin 4) := encodePoint S cap ⟨p i,pm i⟩
    have decode (i : Fin 4) (k : Fin d) : value k (q i k) = p i k :=
      decode_encoded_point S cap ⟨p i,pm i⟩ k
    have qt : q ∈ target := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_,j,?_,?_,?_⟩
      · intro i
        exact Finset.mem_image.mpr ⟨⟨p i,pm i⟩,Finset.mem_attach _ _,rfl⟩
      · intro i k ik
        change value j (q i j) < value j (q k j)
        rw [decode i j,decode k j]
        exact ascending ik
      · intro k kj i
        apply decode_injective (S.image (fun x => x k))
        change value k (q i k) = value k (q 0 k)
        rw [decode i k,decode 0 k]
        simp [p,before k kj]
      · intro k
        refine ⟨a k - (v k/v j)*a j,v k/v j,?_⟩
        intro i
        change value k (q i k) = a k - (v k/v j)*a j + (v k/v j)*value j (q i j)
        rw [decode i k,decode i j]
        dsimp [p]
        field_simp [jn]
        ring
    refine ⟨q,qt,?_⟩
    ext x
    constructor
    · intro xm
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp xm
      have equal : (fun k => value k (q i k)) = p i := funext (decode i)
      rw [equal]
      exact km i
    · intro xm
      obtain ⟨k,hk⟩ := (marks x).mp xm
      obtain ⟨i,hi⟩ := turn.surjective k
      refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
      rw [show (fun j => value j (q i j)) = p i from funext (decode i)]
      dsimp [p]
      rwa [hi]
  choose word member decode using exists_word
  let family := Q.attach.image word
  have inj : Function.Injective word := by
    intro K K' e
    apply Subtype.ext
    rw [← decode K,← decode K',e]
  have inclusion : family ⊆ target := by
    intro q qm
    obtain ⟨K,_,rfl⟩ := Finset.mem_image.mp qm
    exact member K
  calc
    Q.card = family.card := by rw [Finset.card_image_of_injective _ inj,Finset.card_attach]
    _ ≤ target.card := Finset.card_le_card inclusion

theorem affine_lines_from_tuple_count {B : ℕ} {α K : ℝ}
    (bound : ∀ (d : ℕ) (value : Fin d → Fin B → ℝ), (∀ j, Function.Injective (value j)) →
      ∀ S : Finset (Fin d → Fin B), ((orientedTuples value S).card : ℝ) ≤ K*(S.card : ℝ)^α)
    (d : ℕ) (S : Finset (Fin d → ℝ)) (T : Finset (Set (Fin d → ℝ)))
    (cap : ∀ j, (S.image (fun p => p j)).card ≤ B)
    (lines : ∀ L ∈ T, ∃ a v : Fin d → ℝ, v ≠ 0 ∧ L = Set.range (pointAt a v))
    (rich : ∀ L ∈ T, 4 ≤ (S.filter (fun p => p ∈ L)).card) :
    (T.card : ℝ) ≤ K*(S.card : ℝ)^α := by
  classical
  obtain ⟨Q,card,sub,support⟩ := choose_four_supports S T lines rich
  let values (j : Fin d) := decodeAlphabet (B:=B) (S.image (fun p => p j))
  let encoded := S.attach.image (encodePoint S cap)
  have encoded_card : encoded.card = S.card := by
    rw [Finset.card_image_of_injective _ (encode_point_injective S cap),Finset.card_attach]
  calc
    (T.card : ℝ) = (Q.card : ℝ) := by rw [card]
    _ ≤ ((orientedTuples values encoded).card : ℝ) := by
      exact_mod_cast encode_four_supports S cap Q sub support
    _ ≤ K*(encoded.card : ℝ)^α := bound d values (fun j => decode_injective _) encoded
    _ = _ := by rw [encoded_card]

theorem bounded_alphabet_affine_lines (B : ℕ) :
    ∃ α K : ℝ, 1 < α ∧ α < 2 ∧ 0 < K ∧
      ∀ (d : ℕ) (S : Finset (Fin d → ℝ)) (T : Finset (Set (Fin d → ℝ))),
        (∀ j, (S.image (fun p => p j)).card ≤ B) →
        (∀ L ∈ T, ∃ a v : Fin d → ℝ, v ≠ 0 ∧ L = Set.range (pointAt a v)) →
        (∀ L ∈ T, 4 ≤ (S.filter (fun p => p ∈ L)).card) →
        (T.card : ℝ) ≤ K*(S.card : ℝ)^α := by
  obtain ⟨α, K, lower, upper, positive, bound⟩ := oriented_tuples_power B
  exact ⟨α, K, lower, upper, positive, affine_lines_from_tuple_count bound⟩

end Erdos101FiniteAlphabet

#print axioms Erdos101FiniteAlphabet.encode_four_supports
#print axioms Erdos101FiniteAlphabet.bounded_alphabet_affine_lines

#print axioms Erdos101FiniteAlphabet.affine_lines_from_tuple_count

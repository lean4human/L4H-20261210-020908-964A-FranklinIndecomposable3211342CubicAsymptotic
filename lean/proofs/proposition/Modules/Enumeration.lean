import Blocks
namespace LengthCount
open D5.S3.Combinatorics.IndecomposableInversion
open FranklinInversionDefs

theorem starGood (n : ℕ) (hn : 0 < n) : Good n (FranklinInversion.star (n-1)) := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel,FranklinInversion.star]
    refine ⟨by simp, _, k+1, by omega, ?_, ?_, rfl, ?_, ?_⟩
    · rw [List.range'_concat]
      simpa [Nat.add_comm] using
        (List.perm_middle (a := k+1) (l₁ := List.range' 1 k) (l₂ := [])).symm
    · rintro (_|j) hj hl he
      · omega
      have hm := he.mem_iff.mp (show k+1 ∈ ((k+1)::List.range' 1 k).take (j+1) by simp)
      simp at hl hm
      omega
    · rintro ⟨x,hx,_,hs,_⟩
      have sub : [x 2,x 1].Sublist (List.range' 1 k) := hs.tail
      have h := (List.pairwise_cons.mp (List.Pairwise.sublist sub (List.pairwise_lt_range' 1))).1 (x 1) (by simp)
      exact (hx 1 (by decide) (by decide)).asymm h
    · rintro ⟨x,hx,_,hs,_⟩
      have sub : [x 3,x 4,x 2].Sublist (List.range' 1 k) := hs.tail
      have h := (List.pairwise_cons.mp (List.Pairwise.sublist sub (List.pairwise_lt_range' 1))).1 (x 2) (by simp)
      exact (hx 2 (by decide) (by decide)).asymm h

def generate (n : ℕ) (hn : 0 < n) : Option (Triple n) → {p // Good n p}
  | none => ⟨_, starGood n hn⟩
  | some s => ⟨_,valid s⟩

theorem bij (n : ℕ) (hn : 0 < n) : Function.Bijective (generate n hn) := by
  constructor
  · intro a b h
    have eq := congrArg Subtype.val h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some t => exact False.elim (notStar t eq.symm)
    | some s =>
      cases b with
      | none => exact False.elim (notStar s eq)
      | some t => exact congrArg some (distinct eq)
  · rintro ⟨p,hp⟩
    rcases cover hp with e|⟨s,e⟩
    · exact ⟨none,Subtype.ext e.symm⟩
    exact ⟨some s,Subtype.ext e⟩

theorem exactLists (n : ℕ) (hn : 0 < n) :
    Nat.card {p // Good n p} = n.choose 3 + 1 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (bij n hn)), ← tripleCard]
  let _ := Fintype.ofEquiv _ (sets n).symm
  simp [Nat.card_eq_fintype_card]
end LengthCount

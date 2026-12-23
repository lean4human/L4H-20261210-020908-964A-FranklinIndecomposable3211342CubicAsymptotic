import Enumeration
namespace LengthCount
open D5.S3.Combinatorics.Nonnesting.NonnestingDefs
open Franklin3211342Length

def line {n : ℕ} (π : Equiv.Perm (Fin n)) := List.ofFn fun i => (π i).val + 1

theorem linePerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (line π).Perm (List.range' 1 n) := by
  have h : List.ofFn (fun i : Fin n => i.val+1) = List.range' 1 n := by
    apply List.ext_getElem
    · simp
    · intros; simp [Nat.add_comm]
  rw [← h]
  exact π.ofFn_comp_perm (fun i => i.val+1)

theorem ordered {n : ℕ} (π : Equiv.Perm (Fin n)) (l : List ℕ) :
    l.Sublist (line π) ↔ ∃ f : Fin l.length → Fin n, StrictMono f ∧
      ∀ i, l.get i = (π (f i)).val+1 := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  have len : (line π).length = n := List.length_ofFn
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun i => (f i).cast len, fun i j hij => f.strictMono hij, fun i => ?_⟩
    rw [hf]
    simp [line,List.get_eq_getElem]; rfl
  · rintro ⟨f,hf,e⟩
    refine ⟨OrderEmbedding.ofStrictMono (fun i => (f i).cast len.symm)
      (fun _ _ hij => hf hij), fun i => ?_⟩
    rw [e]
    simp [line,List.get_eq_getElem]; rfl

theorem inLine {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (π i).val+1 ∈ line π := List.mem_ofFn.mpr ⟨i,rfl⟩

theorem three {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Occurs [3,2,1] (line π) ↔ Contains321 π := by
  constructor
  · rintro ⟨x,h,_,s,_⟩
    obtain ⟨f,hf,e⟩ := (ordered π [x 3,x 2,x 1]).mp s
    refine ⟨f 0,f 1,f 2,hf (by change (0:ℕ) < 1; decide),hf (by change (1:ℕ) < 2; decide),?_,?_⟩
    · have a : x 1 = _ := e 2
      have b : x 2 = _ := e 1
      have c := h 1 (by decide) (by decide)
      change x 1 < x 2 at c
      omega
    · have a : x 2 = _ := e 1
      have b : x 3 = _ := e 0
      have c := h 2 (by decide) (by decide)
      change x 2 < x 3 at c
      omega
  · rintro ⟨i,j,k,ij,jk,kj,ji⟩
    let x : ℕ → ℕ := fun a => if a = 1 then (π k).val+1 else if a = 2 then (π j).val+1 else (π i).val+1
    refine ⟨x,?_,?_,?_,by simp⟩
    · intro a ha hb
      change a < 3 at hb
      interval_cases a <;> simp [x] <;> omega
    · intro a ha hb
      change a ≤ 3 at hb
      interval_cases a <;> simp [x,inLine]
    · apply (ordered π [x 3,x 2,x 1]).mpr
      refine ⟨![i,j,k],?_,?_⟩
      · apply Fin.strictMono_iff_lt_succ.mpr
        intro a
        fin_cases a <;> simp [ij,jk]
      · intro a
        fin_cases a <;> rfl

theorem four {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Occurs [1,3,4,2] (line π) ↔ Contains1342 π := by
  constructor
  · rintro ⟨x,h,_,s,_⟩
    obtain ⟨f,hf,e⟩ := (ordered π [x 1,x 3,x 4,x 2]).mp s
    have a : x 1 = _ := e 0
    have b : x 2 = _ := e 3
    have c : x 3 = _ := e 1
    have d : x 4 = _ := e 2
    have u : x 1 < x 2 := h 1 (by decide) (by decide)
    have v : x 2 < x 3 := h 2 (by decide) (by decide)
    have w : x 3 < x 4 := h 3 (by decide) (by decide)
    exact ⟨f 0,f 1,f 2,f 3,hf (by change (0:ℕ) < 1; decide),
      hf (by change (1:ℕ) < 2; decide),hf (by change (2:ℕ) < 3; decide),
      by omega,by omega,by omega⟩
  · rintro ⟨i,j,k,l,ij,jk,kl,il,lj,jk'⟩
    let x : ℕ → ℕ := fun a => if a = 1 then (π i).val+1 else if a = 2 then (π l).val+1
      else if a = 3 then (π j).val+1 else (π k).val+1
    refine ⟨x,?_,?_,?_,by simp⟩
    · intro a ha hb
      change a < 4 at hb
      interval_cases a <;> simp [x] <;> omega
    · intro a ha hb
      change a ≤ 4 at hb
      interval_cases a <;> simp [x,inLine]
    · apply (ordered π [x 1,x 3,x 4,x 2]).mpr
      refine ⟨![i,j,k,l],?_,?_⟩
      · apply Fin.strictMono_iff_lt_succ.mpr
        intro a
        fin_cases a <;> simp [ij,jk,kl]
      · intro a
        fin_cases a <;> rfl
end LengthCount

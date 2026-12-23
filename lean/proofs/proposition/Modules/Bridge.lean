import Patterns
namespace LengthCount
open Franklin3211342Length
open D5.S3.Combinatorics.IndecomposableInversion.FranklinInversionDefs

variable {n : ℕ}

theorem lineInj : Function.Injective (@line n) := by
  intro π σ h
  ext i
  have e := congrArg (fun l => l[i.val]?) h
  simpa [line, List.getElem?_eq_getElem,i.isLt] using e

theorem realize (p : List ℕ) (hp : Good n p) : ∃ π : Equiv.Perm (Fin n), line π = p := by
  obtain ⟨len,k,r,_,perm,_⟩ := hp
  have rn : r = n := by simpa [len] using perm.length_eq.symm
  subst r
  have bounds (i : Fin n) : 1 ≤ p[i.val]'(by omega) ∧ p[i.val]'(by omega) < 1+n := by
    have h := perm.mem_iff.mp (List.getElem_mem (show i.val < p.length by omega))
    simpa using h
  let f : Fin n → Fin n := fun i => ⟨p[i.val]'(by omega)-1, by have := bounds i; omega⟩
  have inj : Function.Injective f := by
    intro i j h
    have e := congrArg Fin.val h
    dsimp [f] at e
    have hi := bounds i
    have hj := bounds j
    apply Fin.ext
    exact (perm.nodup_iff.mpr List.nodup_range').getElem_inj_iff.mp
      (show p[i.val]'(by omega) = p[j.val]'(by omega) by omega)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ?_⟩
  apply List.ext_getElem
  · simp [line,len]
  intro i hi hj
  have b := bounds ⟨i,by omega⟩
  simp only [line,List.getElem_ofFn,Equiv.ofBijective_apply,f]
  exact Nat.sub_add_cancel b.1

theorem pref (π : Equiv.Perm (Fin n)) (c a : ℕ) :
    a ∈ (line π).take c ↔ ∃ i : Fin n, i.val < c ∧ (π i).val+1 = a := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j,hj,e⟩
    have h := hj
    simp [line] at h
    refine ⟨⟨j,by omega⟩,by change j < c; omega,?_⟩
    simpa only [List.getElem_take,line,List.getElem_ofFn] using e
  · rintro ⟨i,hi,rfl⟩
    refine ⟨i.val,by simp [line,hi],?_⟩
    simp only [List.getElem_take,line,List.getElem_ofFn]

theorem indec (π : Equiv.Perm (Fin n)) :
    Indecomposable (line π) ↔ IsSumIndecomposable π := by
  have len : (line π).length = n := List.length_ofFn
  constructor
  · intro h c hc hcn
    by_contra! bad
    have closed (σ : Equiv.Perm (Fin n)) (hc' : ∀ i : Fin n, i.val < c → (σ i).val < c) :
        ∀ j : Fin n, j.val < c → (σ.symm j).val < c := by
      let g : Fin c → Fin c := fun a => ⟨(σ (a.castLE hcn.le)).val,hc' _ a.isLt⟩
      have ig : Function.Injective g := by
        intro a b e
        have ev := congrArg Fin.val e
        have eq : σ (a.castLE hcn.le) = σ (b.castLE hcn.le) := Fin.ext ev
        have ee := congrArg Fin.val (σ.injective eq)
        exact Fin.ext ee
      intro j hj
      obtain ⟨a,ha⟩ := (Finite.injective_iff_surjective.mp ig) ⟨j.val,hj⟩
      have ev := congrArg Fin.val ha
      have eq : σ (a.castLE hcn.le) = j := Fin.ext ev
      rw [← eq,σ.symm_apply_apply]
      exact a.isLt
    have seg : ∀ i : Fin n, i.val < c → (π i).val < c := by
      intro i hi
      by_contra! high
      have inv : ∀ j : Fin n, j.val < c → (π.symm j).val < c := by
        intro j hj
        by_contra! he
        have le := bad i (π.symm j) hi he
        rw [π.apply_symm_apply] at le
        omega
      exact Nat.not_lt.mpr high (closed π.symm inv i hi)
    apply h c hc (by omega)
    have nd := (linePerm π).nodup_iff.mpr List.nodup_range'
    apply (List.perm_ext_iff_of_nodup nd.take List.nodup_range').mpr
    intro a
    rw [pref]
    simp only [List.mem_range',Nat.one_mul]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨_,seg i hi,Nat.add_comm _ _⟩
    · rintro ⟨j,hj,rfl⟩
      let b : Fin n := ⟨j,by omega⟩
      exact ⟨π.symm b,closed π seg b hj,by rw [π.apply_symm_apply]; exact Nat.add_comm _ _⟩
  · intro h c hc hcn ep
    obtain ⟨i,j,hi,hj,lt⟩ := h c hc (by omega)
    have mi := ep.mem_iff.mp ((pref π c _).mpr ⟨i,hi,rfl⟩)
    simp at mi
    have mj : (π j).val+1 ∈ List.range' 1 c := by simp; omega
    obtain ⟨u,hu,e⟩ := (pref π c _).mp (ep.mem_iff.mpr mj)
    have := π.injective (Fin.ext (Nat.add_right_cancel e))
    omega

def TargetGood (π : Equiv.Perm (Fin n)) : Prop :=
  0 < n ∧ IsSumIndecomposable π ∧ ¬ Contains321 π ∧ ¬ Contains1342 π

theorem lineGood {π : Equiv.Perm (Fin n)} (h : TargetGood π) : Good n (line π) := by
  refine ⟨List.length_ofFn, inv (line π), ?_⟩
  refine ⟨n, h.1, linePerm π, (indec π).mpr h.2.1, rfl, ?_, ?_⟩
  · exact fun e => h.2.2.1 ((three π).mp e)
  · exact fun e => h.2.2.2 ((four π).mp e)

theorem goodLine {p : List ℕ} (h : Good n p) (π : Equiv.Perm (Fin n)) (e : line π = p) :
    TargetGood π := by
  have hp := h
  rw [← e] at hp
  obtain ⟨len,_,k,hk,perm,ind,_,a,b⟩ := hp
  have lk := perm.length_eq
  simp only [List.length_range'] at lk
  refine ⟨by omega, (indec π).mp ind, ?_, ?_⟩
  · intro c
    exact a ((three π).mpr c)
  · intro c
    exact b ((four π).mpr c)

theorem targetCard (n : ℕ) (hn : 0 < n) : count n = n.choose 3 + 1 := by
  classical
  let s := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => TargetGood π)
  have mem (π : Equiv.Perm (Fin n)) : π ∈ s ↔ TargetGood π := by simp [s]
  let f : ↥s → {p // Good n p} := fun π => ⟨line π.val,lineGood ((mem _).mp π.property)⟩
  have bijective : Function.Bijective f := by
    constructor
    · intro π σ eq
      exact Subtype.ext (lineInj (congrArg Subtype.val eq))
    · rintro ⟨p,hp⟩
      obtain ⟨π,e⟩ := realize p hp
      exact ⟨⟨π,(mem π).mpr (goodLine hp π e)⟩,Subtype.ext e⟩
  have eq := Nat.card_congr (Equiv.ofBijective f bijective)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,exactLists n hn] at eq
  unfold count
  convert eq using 1
  congr 1
  ext π
  rw [mem]
  simp only [TargetGood,Finset.mem_filter,Finset.mem_univ,true_and]

end LengthCount

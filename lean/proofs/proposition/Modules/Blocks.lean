import Target
import D5.S3.Combinatorics.IndecomposableInversion.FranklinInversionClassification

namespace LengthCount
open D5.S3.Combinatorics.IndecomposableInversion
open FranklinInversion FranklinInversionDefs

def Good (n : ℕ) (p : List ℕ) : Prop :=
  p.length = n ∧ ∃ k, p ∈ avoiders k

theorem lengthB (r t d h : ℕ) (hd : d ≤ t) :
    (fiveBlock r t d h).length = r+t+h+1 := by
  simp only [fiveBlock,List.length_append,List.length_cons,List.length_range']
  omega

theorem firstB (r t d h : ℕ) (hr : 1 ≤ r) :
    (fiveBlock r t d h).getD 0 0 = t+1 := by
  cases r with
  | zero => omega
  | succ r => simp [fiveBlock,List.range'_succ]

theorem peakB (r t d h : ℕ) :
    (fiveBlock r t d h).getD (r+(t-d)) 0 = r+t+h+1 := by
  unfold fiveBlock
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem recover {r t d h R T D H : ℕ}
    (hr : 1 ≤ r) (hd : 1 ≤ d) (ht : d ≤ t)
    (hR : 1 ≤ R) (hD : 1 ≤ D) (hT : D ≤ T)
    (e : fiveBlock r t d h = fiveBlock R T D H) :
    r = R ∧ t = T ∧ d = D ∧ h = H := by
  have el := congrArg List.length e
  rw [lengthB _ _ _ _ ht, lengthB _ _ _ _ hT] at el
  have et := congrArg (fun l => l.getD 0 0) e
  rw [firstB _ _ _ _ hr,firstB _ _ _ _ hR] at et
  have te : T = t := by omega
  subst T
  obtain ⟨_,_,hp,_,hv,_,_⟩ := fiveBlock_mem_avoiders r t d h hr (by omega) hd ht
  obtain ⟨_,_,_,_,hw,_,_⟩ := fiveBlock_mem_avoiders R t D H hR (by omega) hD hT
  rw [← e, hv] at hw
  have hpeak := peakB R t D H
  rw [← e, ← el] at hpeak
  have same := (peakB r t d h).trans hpeak.symm
  have l := lengthB r t d h ht
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at same
  have pos := (hp.nodup_iff.mpr List.nodup_range').getElem_inj_iff.mp same
  have prod : r*t = R*t := by omega
  have er := Nat.eq_of_mul_eq_mul_right (show 0 < t by omega) prod
  exact ⟨er,rfl,by omega,by omega⟩

abbrev Triple (n : ℕ) := Fin 3 ↪o Fin n

def blocks {n : ℕ} (s : Triple n) : List ℕ :=
  fiveBlock ((s 2).val - (s 1).val) (s 1).val ((s 0).val+1) (n-1-(s 2).val)

theorem valid {n : ℕ} (s : Triple n) : Good n (blocks s) := by
  have a := s.strictMono (show (0:Fin 3) < 1 by decide)
  have b := s.strictMono (show (1:Fin 3) < 2 by decide)
  unfold blocks
  exact ⟨(lengthB _ _ _ _ (by omega)).trans (by omega),
    _,fiveBlock_mem_avoiders _ _ _ _ (by omega) (by omega) (by omega) (by omega)⟩

theorem distinct {n : ℕ} : Function.Injective (@blocks n) := by
  intro s u e
  have a := s.strictMono (show (0:Fin 3) < 1 by decide)
  have b := s.strictMono (show (1:Fin 3) < 2 by decide)
  have c := u.strictMono (show (0:Fin 3) < 1 by decide)
  have d := u.strictMono (show (1:Fin 3) < 2 by decide)
  unfold blocks at e
  obtain ⟨hr,ht,hd,_⟩ := recover (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e
  ext j
  fin_cases j <;> simp <;> omega


theorem cover {n : ℕ} {p : List ℕ} (hp : Good n p) :
    p = FranklinInversion.star (n-1) ∨ ∃ s : Triple n, blocks s = p := by
  obtain ⟨len,k,hk⟩ := hp
  rcases classification p k hk with e|⟨r,t,d,h,hr,ht,hd,hdt,e,_⟩
  · subst p
    simp [FranklinInversion.star] at len
    rw [← len]; simp
  subst p
  rw [lengthB _ _ _ _ hdt] at len
  let f : Fin 3 → Fin n := ![⟨d-1,by omega⟩,⟨t,by omega⟩,⟨r+t,by omega⟩]
  have mono : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    fin_cases j <;> simp [f] <;> omega
  right
  refine ⟨OrderEmbedding.ofStrictMono f mono, ?_⟩
  change fiveBlock (r+t-t) t (d-1+1) (n-1-(r+t)) = _
  congr 1 <;> omega

theorem notStar {n : ℕ} (s : Triple n) : blocks s ≠ FranklinInversion.star (n-1) := by
  intro e
  have b := s.strictMono (show (1:Fin 3) < 2 by decide)
  have t := congrArg (fun l => l.getD 0 0) e
  unfold blocks at t
  rw [firstB _ _ _ _ (by omega)] at t
  simp [FranklinInversion.star] at t
  omega

noncomputable def sets (n : ℕ) : Triple n ≃ ↥(Finset.univ.powersetCard 3 : Finset (Finset (Fin n))) where
  toFun s := ⟨Finset.univ.image s, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ s.injective]; simp⟩⟩
  invFun a := a.val.orderEmbOfFin (Finset.mem_powersetCard.mp a.property).2
  left_inv s := by
    symm
    apply Finset.orderEmbOfFin_unique'
    intro j
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  right_inv a := Subtype.ext (Finset.image_orderEmbOfFin_univ _ _)

theorem tripleCard (n : ℕ) : Nat.card (Triple n) = n.choose 3 := by
  rw [Nat.card_congr (sets n),Nat.card_eq_fintype_card,Fintype.card_coe,
    Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

end LengthCount

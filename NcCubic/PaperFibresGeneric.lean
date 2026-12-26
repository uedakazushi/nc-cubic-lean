/- Dense opens for affine presentations of the rational maps and rank
obstructions at indeterminacy points. -/
module
public import NcCubic.PaperFibresKernel

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres
open BlockRank Log MvPolynomial Module CubicLocus
variable {k m : ℕ} {I : Type}

theorem Chart.pivot_inr {C : Chart k m I} {s : Fin k} (h : C.pivot = .inr s) : m = 0 := by
  by_contra hm
  let i : Fin m := ⟨0,Nat.pos_of_ne_zero hm⟩
  have hw : C.w = 3 := C.weight_pivot.symm.trans (congrArg weight h)
  obtain ⟨j,hj⟩ := C.e.surjective (.inl i)
  rcases j with ⟨⟩|j
  · exact Sum.inr_ne_inl (h.symm.trans hj)
  · change C.slot j = _ at hj
    have ht := C.weight_slot j
    rw [hj,hw] at ht
    change 1 = 3 * C.d j at ht
    omega

theorem generic_pivot {F : Poly k m} {f : Potentials k m}
    (hN : 5 ≤ 3*k+m) (hf : ∀ s, (f s).IsHomogeneous 3)
    (hsum : F = ∑ s, part f s) (hF : F.IsHomogeneous 3) (hp : Prime F)
    (hn : ∀ j, pderiv j F ≠ 0) (j : Base k m) (hj : ∀ s, j = .inr s → m = 0) :
    Generically 0 (fun x => RegularAt F x ∧ eval x (system f j) ≠ 0) ∧
    Generically F (fun x => RegularAt F x ∧ eval x (system f j) ≠ 0) := by
  have hnd : ¬ F ∣ system f j := by
    cases j with
    | inl i =>
      intro h
      change F ∣ X (.inr i) at h
      have hh := totalDegree_le_of_dvd_of_isDomain h (X_ne_zero _)
      rw [totalDegree_X,hF.totalDegree hp.ne_zero] at hh
      omega
    | inr s =>
      have hm := hj s rfl
      have ht : ∃ t : Fin k, t ≠ s := by
        by_cases h : s.val = 0
        · exact ⟨⟨1,by omega⟩,fun e => by have := congrArg Fin.val e; simp [h] at this⟩
        · exact ⟨⟨0,by omega⟩,fun e => h (congrArg Fin.val e.symm)⟩
      obtain ⟨t,ht⟩ := ht
      exact not_dvd_part hf hsum hF hp hn s t ht
  let g : Fin k → Poly k m := fun s => pderiv (.inl (s,0)) F
  have hg (s : Fin k) : (g s).IsHomogeneous 2 := hF.pderiv
  have hprod : ¬ F ∣ ∏ s, g s := by
    rw [hp.dvd_finsetProd_iff]
    rintro ⟨s,_,hs⟩
    have h := totalDegree_le_of_dvd_of_isDomain hs (hn _)
    rw [hF.totalDegree hp.ne_zero] at h
    exact (by decide : ¬ 3 ≤ 2) (h.trans (hg s).totalDegree_le)
  apply generic_both hp ((weight_system hf j).mul (IsHomogeneous.prod Finset.univ g
    (fun _ => 2) (fun i _ => hg i))) (fun h => (hp.dvd_or_dvd h).elim hnd hprod)
  intro x hx
  rw [map_mul,map_prod] at hx
  have hv := left_ne_zero_of_mul hx
  have hgrad (s : Fin k) : grad F x s ≠ 0 := by
    intro hs
    exact right_ne_zero_of_mul hx (Finset.prod_eq_zero (Finset.mem_univ s) (congrFun hs 0))
  have he : x ∉ (sharp m (grad F x)).range := by
    rw [radial_iff_base hsum hf x hgrad]
    exact fun hz => hv (congrFun hz j)
  exact ⟨fun hz => he (hz.symm ▸ zero_mem _),⟨hgrad,he⟩,hv⟩

theorem generic_charts {F : Poly (k+1) m} {f : Potentials (k+1) m}
    (hN : 5 ≤ 3*(k+1)+m) (hf : ∀ s, (f s).IsHomogeneous 3)
    (hsum : F = ∑ s, part f s) (hF : F.IsHomogeneous 3) (hp : Prime F)
    (hn : ∀ j, pderiv j F ≠ 0) :
    (∀ (I : Type) (C : Chart (k+1) m I),
      Generically 0 (fun x => RegularAt F x ∧ eval x (system f C.pivot) ≠ 0)) ∧
    ∀ (I : Type) (C : Chart k m I),
      Generically F (fun x => RegularAt F x ∧ eval x (truncated f C.pivot) ≠ 0) := by
  constructor
  · intro I C
    exact (generic_pivot hN hf hsum hF hp hn C.pivot (fun _ => Chart.pivot_inr)).1
  · intro I C
    simp_rw [← truncated_eq]
    refine (generic_pivot hN hf hsum hF hp hn _ ?_).2
    intro s hs
    cases he : C.pivot with
    | inl i => simp [he] at hs
    | inr t => exact Chart.pivot_inr he

theorem rank_drop {F : Poly k m} {f : Potentials k m}
    (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3)
    {x : Space k m} (hx : x ≠ 0) (hb : values (system f) x = 0) :
    finrank ℂ (ambientSharp F x).range ≤ 2*k-2 := by
  classical
  rw [ambientSharp,rank_projective _ hx]
  by_cases h : ∀ s, grad F x s ≠ 0
  · rw [ite_eq_left ((radial_iff_base hsum hf x h).mpr hb)]
    simp [h]
  have hne : (Finset.univ.filter (fun s => grad F x s ≠ 0)).card ≠
      (Finset.univ : Finset (Fin k)).card := by
    rw [Ne,Finset.card_filter_eq_iff]
    simpa using h
  have hc := Finset.card_filter_le Finset.univ (fun s => grad F x s ≠ 0)
  rw [Finset.card_univ,Fintype.card_fin] at hc hne
  split <;> omega

end NcCubic.Paper.Fibres

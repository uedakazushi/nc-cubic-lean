/- The vector space of allowed cubic forms in normal coordinates.
A polynomial on the common complement is counted exactly once. -/
module
public import NcCubic.GenericSize

@[expose] public noncomputable section
namespace NcCubic.Paper.Relative
open MvPolynomial BlockRank Module FermatDimensions
open Generic (Small Center pushCenter cubic_finrank)

variable {k m : ℕ}

def center (m : ℕ) : Small m →ₗ[ℂ] Center m where
  toFun g := ⟨aeval (Sum.elim 0 X) g.val, by
    have hg : ∀ i : Fin 3 ⊕ Fin m,
        IsHomogeneous (Sum.elim 0 X i : MvPolynomial (Fin m) ℂ) 1 := by
      rintro (i|j)
      · exact isHomogeneous_zero _ _ _
      · exact isHomogeneous_X _ _
    have hh := (show g.val.IsHomogeneous 3 from g.property).aeval _ hg
    rw [one_mul] at hh
    exact hh⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem center_push (g : Center m) : center m (pushCenter m g) = g := by
  apply Subtype.ext
  change aeval (Sum.elim 0 X) (rename Sum.inr g.val) = _
  rw [aeval_rename]
  exact aeval_X_left_apply _

abbrev Specific (m : ℕ) := (center m).ker
abbrev Allowed (k m : ℕ) := Center m × (Fin k → Specific m)

theorem allowed_finrank (k m : ℕ) : (finrank ℂ (Allowed k m) : ℤ) = allowed k m := by
  have h : Function.Surjective (center m) := fun g => ⟨_,center_push g⟩
  have hr := (center m).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h,finrank_top] at hr
  unfold Allowed
  have : Free ℂ (Specific m) := Module.Free.of_divisionRing ℂ (Specific m)
  have : Free ℂ (Fin k → Specific m) := Module.Free.of_divisionRing ℂ (Fin k → Specific m)
  rw [allowed_eq_block_sum,finrank_prod,finrank_pi_fintype]
  simp only [Center,Generic.Small,Specific,cubic_finrank,Fintype.card_fin,Fintype.card_sum,
    Finset.sum_const,Finset.card_univ,smul_eq_mul] at hr ⊢
  rw [Nat.add_comm 3 m] at hr
  have he : (finrank ℂ (center m).ker : ℤ) = (cubics (m + 3) : ℤ) - cubics m := by
    rw [eq_sub_iff_add_eq,add_comm,← Nat.cast_add,hr]
  push_cast
  rw [he]

def pack (k m : ℕ) : Allowed k m →ₗ[ℂ] Poly k m where
  toFun p := rename Sum.inr p.1.val + ∑ s, rename (blockVariable s) (p.2 s).val.val
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,
      map_add,Finset.sum_add_distrib]
    abel
  map_smul' t p := by simp [smul_add,Finset.smul_sum]

theorem pack_degree (p : Allowed k m) : (pack k m p).IsHomogeneous 3 := by
  apply IsHomogeneous.add (show p.1.val.IsHomogeneous 3 from p.1.property).rename_isHomogeneous
  apply IsHomogeneous.sum
  intro s _
  exact (show (p.2 s).val.val.IsHomogeneous 3 from (p.2 s).val.property).rename_isHomogeneous

def select (s : Fin k) : BlockIndex k m → MvPolynomial (Fin 3 ⊕ Fin m) ℂ :=
  Sum.elim (fun p => if p.1 = s then X (.inl p.2) else 0) (X ∘ Sum.inr)

theorem select_self (s : Fin k) (q : Small m) :
    aeval (select s) (rename (blockVariable s) q.val) = q.val := by
  rw [aeval_rename]
  have he : select (m := m) s ∘ blockVariable s = MvPolynomial.X := by
    funext i
    cases i <;> simp [select,blockVariable]
  rw [he,aeval_X_left_apply]

theorem select_other {s t : Fin k} (h : t ≠ s) (q : Specific m) :
    aeval (select s) (rename (blockVariable t) q.val.val) = 0 := by
  have hc : aeval (Sum.elim 0 X) q.val.val = (0 : MvPolynomial (Fin m) ℂ) :=
    congrArg Subtype.val (LinearMap.mem_ker.mp q.property)
  rw [aeval_rename]
  have he : select (m := m) s ∘ blockVariable t =
      rename Sum.inr ∘ (Sum.elim 0 (X : Fin m → MvPolynomial (Fin m) ℂ)) := by
    funext i
    cases i <;> simp [select,blockVariable,h]
  rw [he,Function.comp_def,← comp_aeval,AlgHom.comp_apply,hc,map_zero]

theorem pack_injective (k m : ℕ) : Function.Injective (pack k m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  change rename Sum.inr p.1.val + ∑ s, rename (blockVariable s) (p.2 s).val.val =
    (0 : Poly k m) at hp
  have hc : p.1 = 0 := by
    have he (s : Fin k) : aeval (Sum.elim 0 X) (rename (blockVariable s) (p.2 s).val.val) =
        (0 : MvPolynomial (Fin m) ℂ) := by
      have hs : (Sum.elim (0 : Fin k × Fin 3 → MvPolynomial (Fin m) ℂ) X) ∘ blockVariable s =
          Sum.elim (0 : Fin 3 → MvPolynomial (Fin m) ℂ) X := by funext i; cases i <;> rfl
      rw [aeval_rename,hs]
      exact congrArg Subtype.val (LinearMap.mem_ker.mp (p.2 s).property)
    have hh := congrArg (aeval (Sum.elim 0 (X : Fin m → MvPolynomial (Fin m) ℂ))) hp
    rw [map_add,map_sum,Finset.sum_eq_zero (fun i _ => he i),add_zero,aeval_rename,map_zero] at hh
    apply Subtype.ext
    exact (aeval_X_left_apply p.1.val).symm.trans hh
  refine Prod.ext hc ?_
  funext s
  rw [hc,Submodule.coe_zero,map_zero,zero_add] at hp
  have hh := congrArg (aeval (select s)) hp
  rw [map_sum,Finset.sum_eq_single s (fun t _ h => select_other h _) (by simp),
    select_self,map_zero] at hh
  exact Subtype.ext (Subtype.ext hh)


def specific (p : Small m) : Specific m :=
  ⟨p - pushCenter m (center m p),LinearMap.mem_ker.mpr (by rw [map_sub,center_push,sub_self])⟩

theorem pack_range (hk : 1 ≤ k) (F : Poly k m) :
    (∃ p, pack k m p = F) ↔ ∃ f : Potentials k m, (∀ s, (f s).IsHomogeneous 3) ∧
      F = ∑ s, rename (blockVariable s) (f s) := by
  classical
  constructor
  · rintro ⟨p,rfl⟩
    let s₀ : Fin k := ⟨0,hk⟩
    let b (s : Fin k) : Small m := (if s = s₀ then pushCenter m p.1 else 0) + (p.2 s).val
    refine ⟨fun s => (b s).val,fun s => (b s).property,?_⟩
    simp only [b,Submodule.coe_add,map_add,Finset.sum_add_distrib]
    change rename Sum.inr p.1.val + (∑ s, rename (blockVariable s) (p.2 s).val.val) = _
    congr 1
    rw [Finset.sum_eq_single s₀]
    · rw [ite_eq_left rfl]
      change _ = rename (blockVariable s₀) (rename Sum.inr p.1.val)
      rw [rename_rename]
      rfl
    · intro s _ hs
      rw [ite_eq_right hs,Submodule.coe_zero,map_zero]
    · simp
  · rintro ⟨f,hf,rfl⟩
    let b (s : Fin k) : Small m := ⟨f s,hf s⟩
    refine ⟨(∑ s,center m (b s),fun s => specific (b s)),?_⟩
    change rename Sum.inr (↑(∑ s,center m (b s) : Center m)) +
      ∑ s, rename (blockVariable s) (f s - rename Sum.inr (center m (b s)).val) = _
    simp only [Submodule.coe_sum,map_sum,map_sub,Finset.sum_sub_distrib,rename_rename]
    exact add_sub_cancel _ _

end NcCubic.Paper.Relative

/- The cone of the join has exactly one plane-curve equation per chosen
block and a coordinate equation for every remaining variable. -/
module
public import NcCubic.JoinProjective
public import NcCubic.JoinFactors
public import NcCubic.Statement

@[expose] public noncomputable section
namespace NcCubic.Join
open MvPolynomial AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k m : ℕ}
abbrev Ternary := MvPolynomial (Fin 3) ℂ
abbrev Constraints (S : Finset (Fin k)) (m : ℕ) :=
  (↥S) ⊕ (↥(Sᶜ : Finset (Fin k)) × Fin 3) ⊕ Fin m

def slot (s : Fin k) (i : Fin 3) : BlockIndex k m := .inl (s,i)
theorem slot_inj (s : Fin k) : Function.Injective (slot (m := m) s) := by
  intro i j
  simp [slot]

variable (S : Finset (Fin k)) (m : ℕ)

def group : BlockIndex k m → Constraints S m
  | .inl (s,i) => if hs : s ∈ S then .inl ⟨s,hs⟩ else
    .inr (.inl (⟨s,Finset.mem_compl.mpr hs⟩,i))
  | .inr a => .inr (.inr a)

def axes (t : Constraints S m) : Set (BlockIndex k m) := {a | group S m a = t}

def equation (p : Fin k → Ternary) :
    Constraints S m → MvPolynomial (BlockIndex k m) ℂ
  | .inl s => rename (slot s.val) (p s.val)
  | .inr (.inl (s,i)) => X (.inl (s.val,i))
  | .inr (.inr a) => X (.inr a)

theorem independent {g p : Fin k → Ternary} (h : ∀ s, Curve (g s) (p s)) :
    Independent (equation S m p) (axes S m) := by
  constructor
  · rintro (s|⟨s,i⟩|a)
    · obtain ⟨d,hd,hp⟩ := (h s).homogeneous
      exact ⟨d,hd,hp.rename_isHomogeneous⟩
    · exact ⟨1,Nat.one_pos,isHomogeneous_X _ _⟩
    · exact ⟨1,Nat.one_pos,isHomogeneous_X _ _⟩
  · rintro (s|⟨s,i⟩|a)
    · exact prime_rename (slot_inj s.val) (h s.val).prime
    · exact X_prime
    · exact X_prime
  · intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj)
  · rintro (s|⟨s,i⟩|a) x y he
    · rw [equation, aeval_rename, aeval_rename]
      congr 2
      funext i
      exact he (show slot (m := m) s.val i ∈ axes S m (.inl s) by
        simp [axes,slot,group,s.property])
    · rw [equation, aeval_X, aeval_X]
      exact he (show Sum.inl (s.val,i) ∈ axes S m (.inr (.inl (s,i))) by
        simp [axes,group,Finset.mem_compl.mp s.property])
    · rw [equation, aeval_X, aeval_X]
      exact he rfl

def Product (p : Fin k → Ternary) (x : BlockIndex k m → ℂ) : Prop :=
  (∀ s ∈ S, aeval (x ∘ slot s) (p s) = 0) ∧
  (∀ s ∉ S, ∀ i, x (.inl (s,i)) = 0) ∧ ∀ a, x (.inr a) = 0

theorem locus_product (p : Fin k → Ternary) :
    locus (equation S m p) Finset.univ = {x | Product S m p x} := by
  ext x
  simp only [locus, Set.mem_ofPred_eq, Finset.mem_univ, forall_true_left, Product]
  constructor
  · intro h
    refine ⟨fun s hs => ?_,fun s hs i => ?_,fun a => ?_⟩
    · simpa only [equation, aeval_rename] using h (.inl ⟨s,hs⟩)
    · simpa only [equation, aeval_X] using h (.inr (.inl (⟨s,Finset.mem_compl.mpr hs⟩,i)))
    · simpa only [equation, aeval_X] using h (.inr (.inr a))
  · rintro ⟨hu,hx,hz⟩ (s|⟨s,i⟩|a)
    · rw [equation, aeval_rename]
      exact hu _ s.property
    · rw [equation, aeval_X]
      exact hx _ (Finset.mem_compl.mp s.property) i
    · rw [equation, aeval_X]
      exact hz a

variable {m} {g p : Fin k → Ternary}

def joinIdeal (m : ℕ) (h : ∀ s, Curve (g s) (p s)) : GrIdeal (BlockIndex k m) :=
  (independent S m h).ideal Finset.univ

theorem joinIdeal_eq (m : ℕ) (h : ∀ s, Curve (g s) (p s)) :
    (joinIdeal S m h).toIdeal = vanishingIdeal ℂ {x | Product S m p x} := by
  rw [← locus_product]
  rfl

theorem projective_join (m : ℕ) (h : ∀ s, Curve (g s) (p s)) {j : ℕ} (hj : S.card = j+1) :
    IsIntegral (scheme (joinIdeal S m h)) ∧
    topologicalKrullDim (scheme (joinIdeal S m h)) = ↑(2*j+1) := by
  apply (independent S m h).projective
  have hl := Finset.card_le_univ S
  simp [BlockIndex, Constraints] at hl ⊢
  omega

end NcCubic.Join

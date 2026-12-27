/- Bounds for the coordinate model in A-v66, Theorem pg-bondal. -/
module
public import NcCubic.JoinFull
public import NcCubic.PaperNormal
public import NcCubic.PaperNonellipticDimension

@[expose] public noncomputable section
namespace NcCubic.Paper
open Geometry MvPolynomial AlgebraicGeometry CategoryTheory BlockRank JacobianBlocks
open Stacks.AlgebraicGeometry.ProjPolyChart
open Join
attribute [local instance] MvPolynomial.gradedAlgebra

namespace Bondal
variable {n k m : ℕ} {Z S : Scheme} {g : Z ⟶ S}

/-- Alternation of the product of j+1 bracket pairs, i.e. the unnormalized
Pfaffian. Over ℂ the omitted scalar is a unit. -/
def power (π : AlgebraicBivector g) (j : ℕ) (U : Z.Opens)
    (v : Fin (j+1) × Bool → Γ(Z,U)) : Γ(Z,U) :=
  ∑ σ : Equiv.Perm (Fin (j+1) × Bool), (Equiv.Perm.sign σ : ℤ) •
    ∏ i, (algebraicBivectorBracket g π).bracket U (v (σ (i,false))) (v (σ (i,true)))

def Whole (π : AlgebraicBivector g) (n : ℕ) : Prop :=
  ∀ j : ℕ, (∀ U : Z.affineOpens, Ideal.span (Set.range (power π j U.1)) =
      (⊥ : Z.IdealSheafData).ideal U) ∧
    IsIso (⊥ : Z.IdealSheafData).subschemeι ∧
    (2*j < n → ↑(2*j+1) ≤ topologicalKrullDim (⊥ : Z.IdealSheafData).subscheme)

theorem zero (g : Z ⟶ S) (hd : topologicalKrullDim Z = n) :
    Whole (0 : AlgebraicBivector g) n := by
  intro j
  refine ⟨?_,inferInstance,?_⟩
  · intro U
    change _ = (⊥ : Ideal _)
    rw [Ideal.span_eq_bot]
    rintro _ ⟨v,rfl⟩
    simp [power]
  · intro hj
    rw [IsHomeomorph.topologicalKrullDim_eq _
      (⊥ : Z.IdealSheafData).subschemeι.homeomorph.isHomeomorph, hd]
    exact_mod_cast hj

variable {F : Poly k m} {f : Potentials k m}

def Inside (hF : F.IsHomogeneous 3) (f : Potentials k m) (j : ℕ) : Prop :=
  ∃ (p : Fin k → Ternary) (hc : ∀ s, Curve (planes f s) (p s)) (T : Finset (Fin k)),
    T.card = j+1 ∧ (joinIdeal T m hc).toIdeal = vanishingIdeal ℂ {x | Product T m p x} ∧
    IsIntegral (scheme (joinIdeal T m hc)) ∧
    topologicalKrullDim (scheme (joinIdeal T m hc)) = ↑(2*j+1) ∧
    ∃ r : scheme (joinIdeal T m hc) ⟶ (rankIdeal hF j).subscheme,
      IsClosedImmersion r ∧ r ≫ (rankIdeal hF j).subschemeι = inclusion (joinIdeal T m hc)

def Bounds (hF : F.IsHomogeneous 3) (f : Potentials k m) (n : ℕ) : Prop :=
  ∀ j : ℕ, Degeneracy.Represents (rankIdeal hF j) (Degeneracy.restrictedZero F (j+1)) ∧
    (j < k → Inside hF f j) ∧ (k ≤ j → rankIdeal hF j = Degeneracy.cubicIdeal hF) ∧
    (2*j < n → ↑(2*j+1) ≤ topologicalKrullDim (rankIdeal hF j).subscheme)

theorem bounds (hF : F.IsHomogeneous 3) (hs : Degeneracy.Isolated F) (hn : 3 ≤ n)
    (he : n+2 = 3*k+m) (hf : ∀ s, (f s).IsHomogeneous 3)
    (hsum : F = ∑ t, part f t) : Bounds hF f n := by
  intro j
  refine ⟨Degeneracy.restricted_sheaf hF _ hs, ?_, full hF, ?_⟩
  · intro hj
    obtain ⟨p,hp⟩ := curves hf
    obtain ⟨T,_,hT⟩ := Finset.exists_subset_card_eq
      (show j+1 ≤ (Finset.univ : Finset (Fin k)).card by simpa using hj)
    obtain ⟨hi,hd,hr,_⟩ := join_in_rank hF hf hsum hp hT
    exact ⟨p,hp,T,hT,joinIdeal_eq T m hp,hi,hd,hr⟩
  · intro hj
    rcases lt_or_ge j k with h|h
    · obtain ⟨p,hp⟩ := curves hf
      obtain ⟨T,_,hT⟩ := Finset.exists_subset_card_eq
        (show j+1 ≤ (Finset.univ : Finset (Fin k)).card by simpa using h)
      exact (join_in_rank hF hf hsum hp hT).2.2.2
    · rw [full hF h,dim_cubic hF hs hn he]
      exact_mod_cast hj

end Bondal
end NcCubic.Paper

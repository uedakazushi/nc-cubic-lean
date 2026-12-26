/- Three finite families of equations in an adapted homogeneous coordinate ring. -/
module
public import NcCubic.GenericRank
public import NcCubic.ExteriorTangent

@[expose] public noncomputable section
namespace NcCubic.Degeneracy
open MvPolynomial BlockRank
open scoped Classical

variable {k m : ℕ}
abbrev Subsets (S : Finset (Fin k)) (j : ℕ) :=
  {I : Finset (Fin k) // I ⊆ S ∧ I.card = j}

abbrev Index (k m j : ℕ) :=
  (Fin m × Subsets (k := k) Finset.univ j × Choice k) ⊕
  (Σ t : Fin k, Fin 3 × Subsets (Finset.univ.erase t) j × Choice k) ⊕
  (Σ t : Fin k, {I : Finset (Fin k) // I ⊆ Finset.univ.erase t ∧ j = I.card+1} × Choice k)

def partials (F : Poly k m) : Array k (Poly k m) :=
  fun s i => pderiv (.inl (s,i)) F

/-- In the third summand I is the chosen set with the radial block t removed. -/
def equation (F : Poly k m) (j : ℕ) : Index k m j → Poly k m
  | .inl (a, I, u) => X (.inr a) * ∏ s ∈ I.val, partials F s (u s)
  | .inr (.inl ⟨t, i, I, u⟩) => X (.inl (t,i)) * ∏ s ∈ I.val, partials F s (u s)
  | .inr (.inr ⟨t, I, u⟩) => radial (partials F) X t * ∏ s ∈ I.val, partials F s (u s)

def equations (F : Poly k m) (j : ℕ) : Ideal (Poly k m) := Ideal.span (Set.range (equation F j))

variable {F : Poly k m}

theorem product_degree (hF : F.IsHomogeneous 3) (I : Finset (Fin k)) (u : Choice k) :
    (∏ s ∈ I, partials F s (u s)).IsHomogeneous (2 * I.card) := by
  have h := IsHomogeneous.prod I (fun s => partials F s (u s)) (fun _ => 2)
    (fun _ _ => hF.pderiv)
  simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using h

theorem radial_degree (hF : F.IsHomogeneous 3) (t : Fin k) :
    (radial (partials F) X t).IsHomogeneous 3 := by
  exact IsHomogeneous.sum _ _ _ fun i _ =>
    (isHomogeneous_X _ _).mul (show (partials F t i).IsHomogeneous 2 from hF.pderiv)

theorem equation_degree (hF : F.IsHomogeneous 3) (j : ℕ) (a : Index k m j) :
    (equation F j a).IsHomogeneous (2*j+1) := by
  rcases a with ⟨a, ⟨I,_,rfl⟩,u⟩ | ⟨t,i,⟨I,_,rfl⟩,u⟩ | ⟨t,⟨I,_,rfl⟩,u⟩
  · rw [equation, Nat.add_comm]
    exact (isHomogeneous_X _ _).mul (product_degree hF I u)
  · rw [equation, Nat.add_comm]
    exact (isHomogeneous_X _ _).mul (product_degree hF I u)
  · rw [equation, show 2*(I.card+1)+1 = 3 + 2*I.card by omega]
    exact (radial_degree hF t).mul (product_degree hF I u)

variable {R : Type*} [CommRing R] (φ : Poly k m →+* R)

def coords : Point k m R := fun i => φ (X i)
def values (F : Poly k m) : Array k R := fun s i => φ (partials F s i)

theorem map_radial (F : Poly k m) (t : Fin k) :
    φ (radial (partials F) X t) = radial (values φ F) (coords φ) t := by
  simp [radial, coords, values]

theorem equations_le (F : Poly k m) (j : ℕ) :
    equations F j ≤ RingHom.ker φ ↔ conditions (values φ F) Finset.univ j (coords φ) := by
  rw [equations, Ideal.span_le, Set.range_subset_iff]
  simp only [SetLike.mem_coe, RingHom.mem_ker, conditions, factors]
  constructor
  · intro h
    refine ⟨fun a I hI hcard u => ?_, fun t i I hI hcard u => ?_,
      fun t _ l hj I hI hcard u => ?_⟩
    · simpa only [equation, map_mul, map_prod, coords, values] using
        h (.inl (a,⟨I,hI,hcard⟩,u))
    · simpa only [equation, map_mul, map_prod, coords, values] using
        h (.inr (.inl ⟨t,i,⟨I,hI,hcard⟩,u⟩))
    · subst l
      simpa only [equation, map_mul, map_prod, map_radial, values] using
        h (.inr (.inr ⟨t,⟨I,hI,hj⟩,u⟩))
  · rintro ⟨hu,hx,hp⟩ (⟨a,⟨I,hI,hcard⟩,u⟩ | ⟨t,i,⟨I,hI,hcard⟩,u⟩ | ⟨t,⟨I,hI,hj⟩,u⟩)
    · rw [equation, map_mul, map_prod]
      exact hu a I hI hcard u
    · rw [equation, map_mul, map_prod]
      exact hx t i I hI hcard u
    · rw [equation, map_mul, map_prod, map_radial]
      exact hp t (Finset.mem_univ _) _ hj I hI rfl u

end NcCubic.Degeneracy

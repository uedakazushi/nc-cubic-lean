/- A locally linear isomorphism of cubic hypersurfaces determines
global conjugation coordinates in PGL.  Local lifts in GL need not
descend.  Compatibility is proved after arbitrary base change,
including on nonreduced intersections. -/
module
public import NcCubic.PolarSpreadPoints
public import NcCubic.PolarNeighborhoodExt

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open CategoryTheory Family
open SchemeAut (over)
open RelativePGL (Tuple raw raw_base)
open Neighborhood (atPrime onBasic form_factor change_factor)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n : ℕ} {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
  {F G : Equation (n+1) A} {φ ψ : over F ≅ over G} {x y : Tuple (n+1) A}

theorem Induces.raw_iff {g k : Change (n+1) A} (hN : 2 ≤ n+1)
    (h : Induces φ g) (l : Induces ψ k) :
    φ = ψ ↔ raw g = raw k :=
  (h.projective_iff hN l).trans (RelativePGL.raw_eq_iff (Nat.succ_pos _) g k).symm

theorem Induces.factor {e : A →+* B} {g : Change (n+1) B}
    (h : Induces (Moving.change F G (F.base e) (G.base e) e rfl rfl φ) g)
    (d : B →+* D) (u : A →+* D) (hd : d.comp e = u) :
    Induces (Moving.change F G (F.base u) (G.base u) u rfl rfl φ) (Change.base d g) := by
  rw [← change_factor φ e d u hd]
  exact h.change _ _ _ _ _

/-- Specify the inducing projective coordinates intrinsically by
testing every local base. -/
def Projects (φ : over F ≅ over G) (x : Tuple (n+1) A) : Prop :=
  ∀ (B : Type) [CommRing B] [IsLocalRing B] (f : A →+* B),
    ∃ g : Change (n+1) B, raw g = f ∘ x ∧
      Induces (Moving.change F G (F.base f) (G.base f) f rfl rfl φ) g

theorem Projects.of_cover (s : Finset A) (hs : Ideal.span (s : Set A) = ⊤)
    (h : ∀ t ∈ s, ∃ g : Change (n+1) (Localization.Away t),
      raw g = algebraMap A _ ∘ x ∧ Induces (onBasic φ t) g) :
    Projects φ x := by
  intro B _ _ f
  obtain ⟨t,ht,hu⟩ := Neighborhood.avoids_prime s hs
    (Ideal.comap f (IsLocalRing.maximalIdeal B))
  have hv : IsUnit (f t) := IsLocalRing.notMem_maximalIdeal.mp hu
  let d : Localization.Away t →+* B := IsLocalization.Away.lift t hv
  have hd : d.comp (algebraMap A _) = f := IsLocalization.Away.lift_comp t hv
  obtain ⟨g,hg,hφ⟩ := h t ht
  refine ⟨Change.base d g,?_,hφ.factor d f hd⟩
  rw [raw_base,hg]
  exact funext fun i => DFunLike.congr_fun hd (x i)

theorem Projects.unique (hN : 2 ≤ n+1) (h : Projects φ x) (l : Projects ψ x) : φ = ψ := by
  apply eq_of_stalks
  intro p _
  obtain ⟨g,hg,hφ⟩ := h _ (algebraMap A (Localization.AtPrime p))
  obtain ⟨k,hk,hψ⟩ := l _ (algebraMap A (Localization.AtPrime p))
  exact (hφ.raw_iff hN hψ).mpr (hg.trans hk.symm)

theorem Projects.point [Algebra ℂ A] (h : Projects φ x) : RelativePGL.IsPoint x := by
  apply RelativePGL.isPoint_local
  intro B _ _ _ f
  obtain ⟨g,hg,_⟩ := h B f.toRingHom
  change RelativePGL.IsPoint (f.toRingHom ∘ x)
  rw [← hg]
  exact RelativePGL.raw_point g

theorem Projects.ext [Algebra ℂ A] (hN : 2 ≤ n+1)
    (h : Projects φ x) (l : Projects φ y) : x = y := by
  apply RelativePGL.ext_tuple
  intro B _ _ _ f
  obtain ⟨g,hg,hφ⟩ := h B f.toRingHom
  obtain ⟨k,hk,hψ⟩ := l B f.toRingHom
  exact hg.symm.trans (((hφ.raw_iff hN hψ).mp rfl).trans hk)

/-- Descent for the mixed coordinates. On intersections the two
changes induce the same isomorphism, hence differ only by a scalar. -/
theorem projects_of_stalks (hN : 2 ≤ n+1) (φ : over F ≅ over G)
    (h : ∀ p : Ideal A, [p.IsPrime] → IsLinear (atPrime φ p)) :
    ∃ x : Tuple (n+1) A, Projects φ x := by
  obtain ⟨s,hs,hg⟩ := finite_linear_cover φ h
  choose g hg using fun t : ↥s => hg t t.property
  have he (a b : ↥s) :
      IsLocalization.Away.awayToAwayRight (P := Localization.Away (a * b : A))
        a.val b.val ∘ raw (g a) =
      IsLocalization.Away.awayToAwayLeft b.val a.val ∘ raw (g b) := by
    let f := algebraMap A (Localization.Away (a * b : A))
    let r : Localization.Away a.val →+* Localization.Away (a * b : A) :=
      IsLocalization.Away.awayToAwayRight a.val b.val
    let d : Localization.Away b.val →+* Localization.Away (a * b : A) :=
      IsLocalization.Away.awayToAwayLeft b.val a.val
    have hr : r.comp (algebraMap A _) = f :=
      RingHom.ext (IsLocalization.Away.awayToAwayRight_eq a.val b.val)
    have hd : d.comp (algebraMap A _) = f :=
      RingHom.ext (IsLocalization.Away.awayToAwayLeft_eq b.val a.val)
    rw [← raw_base,← raw_base]
    exact (((hg a).factor r f hr).raw_iff hN ((hg b).factor d f hd)).mp rfl
  have hc (i : RelativePGL.Vars (n+1)) :=
    (Localization.existsUnique_algebraMap_eq_of_span_eq_top (s : Set A) hs
      (fun t => raw (g t) i) (fun a b => congrFun (he a b) i)).exists
  choose x hx using hc
  refine ⟨x,Projects.of_cover s hs ?_⟩
  exact fun t ht => ⟨g ⟨t,ht⟩,funext fun i => (hx i ⟨t,ht⟩).symm,hg ⟨t,ht⟩⟩

theorem point_of_stalks [Algebra ℂ A] (hN : 2 ≤ n+1) (φ : over F ≅ over G)
    (h : ∀ p : Ideal A, [p.IsPrime] → IsLinear (atPrime φ p)) :
    ∃! m : RelativePGL.Point (n+1) A, Projects φ m.val := by
  obtain ⟨x,hx⟩ := projects_of_stalks hN φ h
  exact ⟨⟨x,hx.point⟩,hx,fun _ hy => Subtype.ext (hy.ext hN hx)⟩

end NcCubic.Paper.Moving

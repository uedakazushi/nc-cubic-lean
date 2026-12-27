/- Descent of scheme isomorphisms with prescribed projective
coordinates. This direction uses no linearity theorem. The equations
and the conjugation coordinates suffice to specify the local lifts. -/
module
public import NcCubic.PolarSpreadGerm
public import NcCubic.PolarNeighborhoodGlue

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open CategoryTheory Family MvPolynomial
open SchemeAut (over)
open RelativePGL (Tuple raw raw_base)
open Neighborhood (atPrime onBasic form_factor)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]
   {F G H : Equation (n+1) A} {φ : over F ≅ over G} {ψ : over G ≅ over H}
   {x y : Tuple (n+1) A}

theorem Projects.exists_iso (hN : 2 ≤ n+1) (F G : Equation (n+1) A)
    (x : Tuple (n+1) A) (h : ∀ p : Ideal A, [p.IsPrime] → LiftsAt F G x p) :
    ∃! φ : over F ≅ over G, Projects φ x := by
  obtain ⟨s,hs,hl⟩ := lifts_cover F G x h
  choose k hk hg using fun t : ↥s => hl t t.property
  let a (t : A) := algebraMap A (Localization.Away t)
  let z (t : A) (ht : t ∈ s) :=
    RelativePGL.LinearChange.overIso (F.base (a t)) (G.base (a t)) (k ⟨t,ht⟩) (hg ⟨t,ht⟩)
  have hz (t : A) (ht : t ∈ s) : Induces (z t ht) (k ⟨t,ht⟩) := ⟨hg ⟨t,ht⟩,rfl⟩
  have ex : ∃ φ : over F ≅ over G, ∀ t (ht : t ∈ s), onBasic φ t = z t ht := by
    apply glue F G s hs z
    intro t ht u hu B _ f r d hr hd
    have ht' := (hz t ht).change _ _ r (form_factor F _ r f hr) (form_factor G _ r f hr)
    have hu' := (hz u hu).change _ _ d (form_factor F _ d f hd) (form_factor G _ d f hd)
    apply (ht'.raw_iff hN hu').mpr
    rw [raw_base,raw_base,hk,hk]
    exact funext fun i => (DFunLike.congr_fun hr (x i)).trans (DFunLike.congr_fun hd (x i)).symm
  obtain ⟨φ,hφ⟩ := ex
  have hproj : Projects φ x := by
    apply Projects.of_cover s hs
    exact fun t ht => ⟨k ⟨t,ht⟩,hk ⟨t,ht⟩,by rw [hφ]; exact hz t ht⟩
  exact ⟨φ,hproj,fun _ hψ => hψ.unique hN hproj⟩

theorem Projects.apply [IsLocalRing B] (h : Projects φ x) (F' G' : Equation (n+1) B)
    (e : A →+* B) (hF : F'.form = map e F.form) (hG : G'.form = map e G.form) :
    ∃ g : Change (n+1) B, raw g = e ∘ x ∧ Induces (change F G F' G' e hF hG φ) g := by
  have h₁ : F' = F.base e := Equation.ext hF
  have h₂ : G' = G.base e := Equation.ext hG
  subst F' G'
  exact h B e

theorem Projects.base (h : Projects φ x) (F' G' : Equation (n+1) B)
    (e : A →+* B) (hF : F'.form = map e F.form) (hG : G'.form = map e G.form) :
    Projects (change F G F' G' e hF hG φ) (e ∘ x) := by
  intro D _ _ f
  have hF' : (F'.base f).form = map (f.comp e) F.form := by
    change map f F'.form = _
    rw [hF,map_map]
  have hG' : (G'.base f).form = map (f.comp e) G.form := by
    change map f G'.form = _
    rw [hG,map_map]
  rw [change_comp F G F' G' e hF hG _ _ f rfl rfl (f.comp e) hF' hG' rfl φ]
  exact h.apply _ _ _ hF' hG'

theorem Induces.projects {g : Change (n+1) A} (h : Induces φ g) : Projects φ (raw g) :=
  fun _ _ _ f => ⟨Change.base f g,raw_base _ _,h.change _ _ f rfl rfl⟩

theorem Projects.trans (h : Projects φ x) (l : Projects ψ y) :
    Projects (φ ≪≫ ψ) (RelativePGL.compose y x) := by
  intro B _ _ f
  obtain ⟨g,hg,hφ⟩ := h B f
  obtain ⟨k,hk,hψ⟩ := l B f
  rw [change_trans F G (F.base f) (G.base f) f rfl rfl H (H.base f) rfl φ ψ]
  refine ⟨k*g,?_,hφ.trans hψ⟩
  rw [RelativePGL.raw_mul,hg,hk,RelativePGL.compose_base]

theorem Projects.symm (h : Projects φ x) : Projects φ.symm (RelativePGL.inverse x) := by
  intro B _ _ f
  obtain ⟨g,hg,hφ⟩ := h B f
  rw [change_symm F G (F.base f) (G.base f) f rfl rfl φ]
  refine ⟨g⁻¹,?_,hφ.symm⟩
  rw [RelativePGL.raw_inv,hg,RelativePGL.inverse_base]

end NcCubic.Paper.Moving

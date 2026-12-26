/- An affine open parametrizing GL × Gₘ and its generic change. -/
module
public import NcCubic.PaperRelativeGroupYoneda

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeGroup
open Family MvPolynomial
variable {N : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

abbrev GLPoly (N : ℕ) := MvPolynomial (Option (Entry N)) ℂ

def GLmatrix (N : ℕ) : Matrix (Fin N) (Fin N) (GLPoly N) :=
  Matrix.of fun i j => X (some (i,j))

def GLdelta (N : ℕ) : GLPoly N := (GLmatrix N).det * X none

abbrev GLring (N : ℕ) := Localization.Away (GLdelta N)

def GLvalue (g : Change N A) : GLPoly N →ₐ[ℂ] A :=
  aeval fun v => match v with
    | some (i,j) => g.1.val i j
    | none => ↑g.2

theorem GLvalue_matrix (g : Change N A) :
    (GLvalue g).toRingHom.mapMatrix (GLmatrix N) = g.1.val := by
  ext i j
  simp [GLvalue,GLmatrix]

theorem GLvalue_delta (g : Change N A) : IsUnit (GLvalue g (GLdelta N)) := by
  change IsUnit ((GLvalue g).toRingHom ((GLmatrix N).det * X none))
  rw [map_mul,RingHom.map_det,GLvalue_matrix]
  refine IsUnit.mul ((Matrix.isUnit_iff_isUnit_det _).mp g.1.isUnit) ?_
  simp [GLvalue]

theorem GLdelta_ne (N : ℕ) : GLdelta N ≠ 0 := by
  intro he
  have h := GLvalue_delta (1 : Change N ℂ)
  rw [he,map_zero] at h
  exact h.ne_zero rfl

instance GLring_domain (N : ℕ) : IsDomain (GLring N) :=
  Localization.Away.isDomain (GLdelta_ne N)

def GLmap (N : ℕ) := Algebra.algHom ℂ (GLPoly N) (GLring N)

theorem GLexists (N : ℕ) :
    ∃ g : Change N (GLring N), g.1.val = (GLmap N).toRingHom.mapMatrix (GLmatrix N) ∧
      (g.2 : GLring N) = GLmap N (X none) := by
  have h : IsUnit ((GLmap N).toRingHom ((GLmatrix N).det * X none)) :=
    IsLocalization.Away.algebraMap_isUnit (GLdelta N)
  rw [map_mul,RingHom.map_det,IsUnit.mul_iff] at h
  obtain ⟨g,hg⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr h.1
  obtain ⟨u,hu⟩ := h.2
  exact ⟨(g,u),hg,hu⟩

def generic (N : ℕ) : Change N (GLring N) := (GLexists N).choose

theorem generic_value (g : Change N A) : ∃ f : GLring N →ₐ[ℂ] A,
    Change.base f.toRingHom (generic N) = g := by
  let v : {f : GLPoly N →ₐ[ℂ] A // IsUnit (f (GLdelta N))} := ⟨GLvalue g,GLvalue_delta g⟩
  obtain ⟨f,hf⟩ := (away (GLdelta N) A).surjective v
  have he (p : GLPoly N) : f (GLmap N p) = GLvalue g p := congrArg (fun z => z.val p) hf
  obtain ⟨hg,hu⟩ := (GLexists N).choose_spec
  refine ⟨f,Prod.ext (Units.ext ?_) (Units.ext ?_)⟩
  · ext i j
    change f ((GLexists N).choose.1.val i j) = _
    rw [hg]
    exact (he (X (some (i,j)))).trans (aeval_X _ _)
  · change f ((GLexists N).choose.2 : GLring N) = _
    rw [hu]
    exact (he (X none)).trans (aeval_X _ _)

end NcCubic.Paper.RelativeGroup

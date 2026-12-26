/- Entry points for reviewed statements of poisson-cubic A-v66. -/
module

public import NcCubic.ProjectiveRank
public import NcCubic.FermatDimensions
public import NcCubic.PaperPencil
public import NcCubic.PaperLinearize
public import NcCubic.BlockRank
public import NcCubic.PaperBlocksIdeal
public import NcCubic.PaperJacobiPolynomial
public import NcCubic.CubicLocus
public import NcCubic.PaperBlocksSquare
public import NcCubic.GenericRank
public import NcCubic.TangentRank
public import NcCubic.PaperGradient
public import NcCubic.PaperLie
public import NcCubic.PaperQuadratic
public import NcCubic.PaperBlocks
public import NcCubic.PaperEulerCoefficients
public import NcCubic.PaperEulerBracket
public import NcCubic.PaperBlockRank
public import NcCubic.PaperJacobiSheaf
public import NcCubic.PaperSmooth
public import NcCubic.RatioRank
public import NcCubic.PaperZeroBlock
public import NcCubic.BracketRank
public import NcCubic.NormalCoordinates
public import NcCubic.PaperJacobiBaseChange
public import NcCubic.PaperJacobiParameters
public import NcCubic.PaperCasimirPolynomial
public import NcCubic.PaperMinorData
public import NcCubic.PaperMinorCertificate
public import NcCubic.PaperMinorEntries
public import NcCubic.PaperMinorLinearization
public import NcCubic.PaperMinorRank
public import NcCubic.PaperMinor
public import NcCubic.ConeRank
public import NcCubic.PaperCasimirLocal
public import NcCubic.PointEvaluation
public import NcCubic.PaperThickeningBasis
public import NcCubic.PaperThickeningChart
public import NcCubic.PaperThickeningSplit
public import NcCubic.PaperThickeningFermat
public import NcCubic.PaperThickeningProj
public import NcCubic.PaperThickening
public import NcCubic.ChartRank
public import NcCubic.NormalRank
public import NcCubic.PaperCasimirSheaf
public import NcCubic.PaperCasimirLinear
public import NcCubic.ExteriorSplit
public import NcCubic.PaperCasimirParameters
public import NcCubic.PaperNonellipticCoordinates
public import NcCubic.PaperNonellipticDual
public import NcCubic.PaperNonellipticNormal
public import NcCubic.PaperNonellipticTangent
public import NcCubic.PaperNonellipticPlane
public import NcCubic.PaperNonellipticDeterminant
public import NcCubic.PaperNonellipticComponent
public import NcCubic.ExteriorBlock
public import NcCubic.ExteriorCriteria
public import NcCubic.PaperCasimir
public import NcCubic.PaperCasimirPotentials
public import NcCubic.PaperCoverRegular
public import NcCubic.PaperCoverHilbert
public import NcCubic.PaperCoverComparison
public import NcCubic.PaperCoverLift
public import NcCubic.PaperCoverGeneration
public import NcCubic.PaperCoverBasis
public import NcCubic.PaperCoverMonomial
public import NcCubic.PaperCoverQuadrics
public import NcCubic.EulerProjection
public import NcCubic.PaperNonellipticCurves
public import NcCubic.PaperNonellipticDimension
public import NcCubic.PaperNonellipticGeometry
public import NcCubic.PaperNonellipticIntrinsic
public import NcCubic.PaperNonellipticRestriction
public import NcCubic.ExteriorRecursion
public import NcCubic.PaperCoverBlocks
public import NcCubic.PaperLogDeterminant
public import NcCubic.ExteriorTangent
public import NcCubic.PaperLogDifferential
public import NcCubic.PaperCoverDimension
public import NcCubic.PaperCoverFlat
public import NcCubic.PaperCoverProj
public import NcCubic.PaperCoverProjection
public import NcCubic.PaperLogDescent
public import NcCubic.PaperLogForms
public import NcCubic.PaperLogPower
public import NcCubic.PaperLogTwist
public import NcCubic.PaperRepresentation
public import NcCubic.DegeneracyPolynomials
public import NcCubic.DegeneracyCharts
public import NcCubic.DegeneracySheaf
public import NcCubic.DegeneracyBracket
public import NcCubic.PaperIdeal
public import NcCubic.PaperCoverDegree
public import NcCubic.PaperCoverGluing
public import NcCubic.PaperCoverPoints
public import NcCubic.PaperCoverProduct
public import NcCubic.PaperJacobiExtraction
public import NcCubic.PaperLogBlock
public import NcCubic.PaperNonellipticDifferential
public import NcCubic.PaperNonellipticJacobiIdeal
public import NcCubic.PaperNonellipticJacobiMap
public import NcCubic.PaperNonellipticJacobiSections
public import NcCubic.PaperNonellipticJacobiSheaf
public import NcCubic.PaperNonellipticMixed
public import NcCubic.PaperNonellipticTriderivations
public import NcCubic.PaperCoverAmalgam
public import NcCubic.PaperCoverCoordinates
public import NcCubic.PaperCoverFiber
public import NcCubic.PaperLogComplement
public import NcCubic.PaperNonellipticBivectorComparison
public import NcCubic.PaperNonellipticQuadrics
public import NcCubic.PaperLogVolume
public import NcCubic.PaperNonellipticBivector
public import NcCubic.JoinProduct
public import NcCubic.PaperCoverSheaf
public import NcCubic.PaperEulerIso
public import NcCubic.PaperEulerProjectivization
public import NcCubic.PaperNonelliptic
public import NcCubic.PaperNonellipticDualPoints
public import NcCubic.PaperNonellipticLocus
public import NcCubic.JoinHeight
public import NcCubic.JoinProjective
public import NcCubic.NormalData
public import NcCubic.PaperNormal
public import NcCubic.PaperCover
public import NcCubic.PaperCoverAdjunction
public import NcCubic.PaperCoverExt
public import NcCubic.PaperCoverExtGrading
public import NcCubic.PaperEuler
public import NcCubic.PaperJacobi
public import NcCubic.PaperJacobiLift
public import NcCubic.PaperLogFrame
public import NcCubic.PaperLogVolumeIdentity
public import NcCubic.JoinFactors
public import NcCubic.JoinSystem
public import NcCubic.PaperFermatClosed
public import NcCubic.PaperFermatParameters
public import NcCubic.PaperFermatParametrization
public import NcCubic.PaperFermatPartition
public import NcCubic.PaperFermatPlucker
public import NcCubic.PaperFermatSeparation
public import NcCubic.PaperLogAdjunction
public import NcCubic.PaperLogIndices
public import NcCubic.PaperLogProjective
public import NcCubic.PaperLogProjectiveVolume
public import NcCubic.PaperLogRestriction
public import NcCubic.PaperSupportCombinatorics
public import NcCubic.JoinContainment
public import NcCubic.JoinImmersion
public import NcCubic.PaperFermatGrassmann
public import NcCubic.PaperFermatProduct
public import NcCubic.PaperFermatSum
public import NcCubic.PaperFermatTensor
public import NcCubic.PaperLog
public import NcCubic.PaperLogFormula
public import NcCubic.PaperSupportAlgebra
public import NcCubic.PaperFermatChart
public import NcCubic.PaperFermatChartInverse
public import NcCubic.PaperFermatDimension
public import NcCubic.PaperFibresBase
public import NcCubic.PaperFibresChart
public import NcCubic.PaperFibresCone
public import NcCubic.PaperFibresWeighted
public import NcCubic.PaperSupport
public import NcCubic.PaperSupportCoproduct
public import NcCubic.PaperSupportDisjoint
public import NcCubic.PaperSupportLoci
public import NcCubic.PaperSupportProduct
public import NcCubic.PaperSupportZero
public import NcCubic.JoinFull
public import NcCubic.PaperBondal
public import NcCubic.PaperFermatBasis
public import NcCubic.PaperFermatCover
public import NcCubic.PaperFermatEquation
public import NcCubic.PaperFermatPoisson
public import NcCubic.PaperFibres
public import NcCubic.PaperFibresDifferential
public import NcCubic.PaperFibresGeneric
public import NcCubic.PaperFibresKernel
public import NcCubic.GenericExtension
public import NcCubic.GenericTwo
public import NcCubic.PaperFermatComponents
public import NcCubic.PaperFermatCounting
public import NcCubic.PaperFermatGeneric
public import NcCubic.PaperFermatGeometry
public import NcCubic.PaperFermatOpen
public import NcCubic.PaperFermatProductPoints
public import NcCubic.PaperFermatRank
public import NcCubic.PaperFermatScheme
public import NcCubic.PaperIntegralsTopology
public import NcCubic.PaperZeroCIDifferentials
public import NcCubic.PaperZeroCIDimension
public import NcCubic.PaperZeroCIFiber
public import NcCubic.PaperZeroCIIdeal
public import NcCubic.PaperZeroCIIntersection
public import NcCubic.PaperZeroCIProjective
public import NcCubic.PaperZeroCIRegular
public import NcCubic.GenericPlucker
public import NcCubic.GenericFixed
public import NcCubic.PaperIntegralsImplicit
public import NcCubic.PaperIntegralsSection
public import NcCubic.PaperIntegralsConstant
public import NcCubic.PaperIntegralsMaximal
public import NcCubic.PaperIntegralsRank
public import NcCubic.GenericSize
public import NcCubic.GenericPair
public import NcCubic.GenericAdjugate
public import NcCubic.GenericParameters
public import NcCubic.GenericProper
public import NcCubic.GenericOpen
public import NcCubic.PaperGeneric
public import NcCubic.PaperFamilyCoefficients
public import NcCubic.PaperFamilyCondition
public import NcCubic.PaperFamilyContraction
public import NcCubic.PaperFamilyCovariance
public import NcCubic.PaperFamilyDerivative
public import NcCubic.PaperFamilyExterior
public import NcCubic.PaperFamilyOpen
public import NcCubic.PaperFamilySmooth
public import NcCubic.PaperFamilyTensor
public import NcCubic.PaperFamilyVariables
public import NcCubic.PaperFamilyWeights
public import NcCubic.PaperIntegralsAtlas
public import NcCubic.PaperIntegralsClosed
public import NcCubic.PaperIntegralsCyclic
public import NcCubic.PaperIntegralsForm
public import NcCubic.PaperIntegralsInverse
public import NcCubic.PaperIntegralsTangent
public import NcCubic.PaperZeroCIAffine
public import NcCubic.PaperZeroCICenter
public import NcCubic.PaperZeroCICone
public import NcCubic.PaperZeroCICriterion
public import NcCubic.PaperZeroCIDepth
public import NcCubic.PaperZeroCIEliminate
public import NcCubic.PaperZeroCIFamily
public import NcCubic.PaperZeroCIGeneric
public import NcCubic.PaperZeroCILocalCone
public import NcCubic.PaperZeroCIParameters
public import NcCubic.PaperZeroCIParametric
public import NcCubic.PaperZeroCIRank
public import NcCubic.PaperZeroCISmooth
public import NcCubic.PaperZeroCIVariations
public import NcCubic.HessianProjector
public import NcCubic.PaperFamilyAlgebra
public import NcCubic.PaperFamilyChange
public import NcCubic.PaperFamilyEquation
public import NcCubic.PaperFamilyLine
public import NcCubic.PaperFamilyPair
public import NcCubic.PaperFamilyProjective
public import NcCubic.PaperFamilyTransition
public import NcCubic.PaperIntegrals
public import NcCubic.PaperIntegralsLeaf
public import NcCubic.PaperIntegralsOverlap
public import NcCubic.PaperZeroCIFixed
public import NcCubic.PaperZeroCIGeneral
public import NcCubic.HessianExample
public import NcCubic.HessianSymmetrizer
public import NcCubic.HessianRanks
public import NcCubic.HessianDet
public import NcCubic.HessianReducible
public import NcCubic.PaperClosureCoordinates
public import NcCubic.PaperClosureDescent
public import NcCubic.PaperClosureDimension
public import NcCubic.PaperClosureFlag
public import NcCubic.PaperClosureGerm
public import NcCubic.PaperClosureProduct
public import NcCubic.PaperClosureSection
public import NcCubic.PaperEllipticCI
public import NcCubic.PaperEllipticForms
public import NcCubic.PaperEllipticLocalCM
public import NcCubic.PaperEllipticPfaffian
public import NcCubic.PaperFamilyAffine
public import NcCubic.PaperFamilyAtlas
public import NcCubic.PaperFamilyNormalize
public import NcCubic.PaperFamilyPoints
public import NcCubic.PaperReducible
public import NcCubic.PaperClosureCone
public import NcCubic.PaperClosureDensity
public import NcCubic.LiftingDerivation
public import NcCubic.LiftingDivision
public import NcCubic.LiftingSections
public import NcCubic.LiftingComponents
public import NcCubic.LiftingField
public import NcCubic.LiftingAffine
public import NcCubic.LiftingCollapse
public import NcCubic.LiftingProjective
public import NcCubic.LiftingVanishing
public import NcCubic.PaperClosure
public import NcCubic.PaperClosureFibre
public import NcCubic.PaperClosureLinear
public import NcCubic.PaperClosureSystems
public import NcCubic.PaperElliptic
public import NcCubic.PaperEllipticCartier
public import NcCubic.PaperEllipticCurves
public import NcCubic.PaperEllipticDivisor
public import NcCubic.PaperEllipticFrame
public import NcCubic.PaperEllipticGeometry
public import NcCubic.PaperEllipticJacobian
public import NcCubic.PaperEllipticModular
public import NcCubic.PaperEllipticMultiplicity
public import NcCubic.PaperEllipticNormal
public import NcCubic.PaperEllipticOrder
public import NcCubic.PaperEllipticPartial
public import NcCubic.PaperEllipticPoisson
public import NcCubic.PaperEllipticRank
public import NcCubic.PaperEllipticSingular
public import NcCubic.PaperEllipticTransverse
public import NcCubic.PaperFamilyAlternate
public import NcCubic.PaperFamilyAlternating
public import NcCubic.PaperFamilyBiderivation
public import NcCubic.PaperFamilyBivector
public import NcCubic.PaperFamilyCech
public import NcCubic.PaperFamilyChart
public import NcCubic.PaperFamilyChartSeparation
public import NcCubic.PaperFamilyColumns
public import NcCubic.PaperFamilyCorrection
public import NcCubic.PaperFamilyDescent
public import NcCubic.PaperFamilyDeterminant
public import NcCubic.PaperFamilyDirectional
public import NcCubic.PaperFamilyExact
public import NcCubic.PaperFamilyFibres
public import NcCubic.PaperFamilyGlobalJacobi
public import NcCubic.PaperFamilyGlobalLift
public import NcCubic.PaperFamilyHorizontal
public import NcCubic.PaperFamilyHypersurface
public import NcCubic.PaperFamilyJacobiLift
public import NcCubic.PaperFamilyJacobiator
public import NcCubic.PaperFamilyNumerators
public import NcCubic.PaperFamilyOperators
public import NcCubic.PaperFamilyPolynomialExact
public import NcCubic.PaperFamilyReadout
public import NcCubic.PaperFamilyRegular
public import NcCubic.PaperFamilyRelations
public import NcCubic.PaperFamilyRepresentation
public import NcCubic.PaperFamilySections
public import NcCubic.PaperFamilySlice
public import NcCubic.PaperFamilySliceBracket
public import NcCubic.PaperFamilySyzygy
public import NcCubic.PaperFamilyTestJacobi
public import NcCubic.PaperFamilyUniqueness
public import NcCubic.PaperFamilyUnshift
public import NcCubic.PaperThreefoldChart
public import NcCubic.PaperThreefoldCurve
public import NcCubic.PaperThreefoldEquation
public import NcCubic.PaperThreefoldLength
public import NcCubic.PaperThreefoldPencil
public import NcCubic.PaperThreefoldRoots
public import NcCubic.PaperThreefoldSurface
public import NcCubic.PaperThreefoldZeros
public import NcCubic.PaperZeroCIIntegral
public import NcCubic.LiftingExtension
public import NcCubic.LiftingSmooth
public import NcCubic.LiftingThickening
public import NcCubic.PaperFamilyChartBase
public import NcCubic.PaperFamilyJacobiScheme
public import NcCubic.PaperFamilyLinear
public import NcCubic.PaperFamilyNaturality
public import NcCubic.PaperFamilySectionBase
public import NcCubic.PaperHessianPencil
public import NcCubic.PaperThreefold
public import NcCubic.PaperThreefoldGeneric
public import NcCubic.PaperThreefoldPoisson

@[expose] public section
namespace NcCubic.Paper
open Module LinearMap
open scoped Classical

/-- A bivector is represented by its alternating sharp map. The formula
uses the quotient and its transpose directly, independently of quotientSharp. -/
def ProjectiveRankStatement : Prop :=
  ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (b : Dual K V →ₗ[K] V) (L : Submodule K V) (r : ℕ),
    (∀ φ : Dual K V, φ (b φ) = 0) → finrank K L = 1 → finrank K b.range = 2 * r →
    finrank K (L.mkQ.comp (b.comp L.mkQ.dualMap)).range =
      if L ≤ b.range then 2 * r - 2 else 2 * r

theorem projectiveRank : ProjectiveRankStatement := by
  intro K V _ _ _ _ b L r hb hL hr
  exact ProjectiveRank.projective_rank_of_rank_eq hb hL hr

open FermatDimensions

/-- Arithmetic used for component counts. No assertion that a given
scheme or stack actually has these numerical dimensions is made here. -/
def NumbersStatement : Prop :=
  (∀ parts : List ℕ, (∀ b ∈ parts, 3 ≤ b) →
    (parts.map fun b => 3 * (b - 3) + 1).sum = 3 * parts.sum - 8 * parts.length ∧
    3 * parts.length ≤ parts.sum) ∧
  (∀ k m : ℕ, allowed k m = (cubics m : ℤ) + (k : ℤ) * ((cubics (m + 3) : ℤ) - cubics m)) ∧
  (∀ N k m : ℕ, N = 3 * k + m →
    ((N : ℤ)^2 - (8 * (k : ℤ) + (m : ℤ)^2 + 3 * k * m) + allowed k m - 1) -
      ((N : ℤ)^2 - 1) = relativeDim N k) ∧
  (∀ N k : ℕ, 3 * (k + 1) ≤ N → relativeDim N k - relativeDim N (k + 1) =
    3 * (3 * (k : ℤ) - 1) * ((N : ℤ) - 3 * k) + 8) ∧
  (∀ N k l : ℕ, 1 ≤ k → k < l → 3 * l ≤ N → relativeDim N l < relativeDim N k) ∧
  (∀ N k : ℕ, 2 ≤ k → 3 * k ≤ N → 0 < codimBound N k)

theorem numbers : NumbersStatement :=
  ⟨fixedDim_sum, allowed_eq_block_sum, fun _ _ _ => relativeDim_eq_quotient,
    fun _ _ => relativeDim_sub_succ, fun _ _ _ => relativeDim_strictAnti,
    fun _ _ => codimBound_pos⟩

end NcCubic.Paper

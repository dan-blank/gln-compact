import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProducts
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointExistence

open AbsoluteGrothendieck.CrossedProductTowers (BoundedFamilyUltralimitExists ChowFormHyperplanePoints
  ChowFormSupportDimLeOne ChowFormSupportEq LimitProperties PencilGaussBound)
open AbsoluteGrothendieck.L0 (AbelRelationGenusZero ClassesOfPoint CofinalityStatement Ctx Eqv EtaBoundByIndex
  EtaEmbeddingNaturality EtaExistsUnique FamilyContainsLevel GaussField₂ LevelEtaRankOne
  OldEtaComponentsExtensionBound OldEtaComponentsGrowthBound Pt Qb Step StepProperties Tr
  TransportPreservesMultiplicity chi form)


namespace AbsoluteGrothendieck.CrossedProductExtension.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
noncomputable section

variable (p : ℕ) [Fact p.Prime]

variable {p}
variable (p)

variable {p}

namespace Pt
variable {X : Ctx p} {M : AbsoluteGrothendieck.L0.Mod X} (z : Pt M)
def Alg (A : Arith X) : Prop :=
  ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M.V,
    A.ρ1 u v ∈ M.V ∧ ∀ j, form (z.c j) (M.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form (z.c j) (M.ab v)

end Pt

end
end AbsoluteGrothendieck.CrossedProductExtension.L0


namespace AbsoluteGrothendieck.CrossedProductExtension.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
noncomputable section
open AbsoluteGrothendieck.L0 (Bare IsMod eps toV)
variable (p : ℕ) [Fact p.Prime]

def GaussPointExistence₃ : Prop :=
  isCompatibleRootsOfUnity p (eps p) ∧ (∀ g : ℕ, Nonempty (GaussField₂ p g)) ∧
  (∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F),
    MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → ∀ c0 : Fin n, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (x c0) → AbsoluteGrothendieck.L0.Good p ρ) ∧
  ∀ X : Ctx p, (∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∃ M : AbsoluteGrothendieck.L0.Mod X, M.V = V ∧ M.IsFull) ∧
    (∀ (V : Subgroup X.F) (d e R : ℕ) (b : Fin R → V) (act : OpenInertiaAction p (d + 1 + e))
      (ab : X.F → Fin (d + 1 + e) → ℤ_[p]) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
      (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])), IsOpen (V : Set X.F) → IsFreeProPBasis p V R b →
      Pair p X.ρ V act ab → openActionHodgeTateData p d e act c up → ∃ D T, IsMod X V d e R b ab D T) ∧
    ∀ M : AbsoluteGrothendieck.L0.Mod X, 2 ≤ M.R ∧ Nonempty (Pt M) ∧ (∀ A : Arith X, M.IsFull → ∃ z : Pt M, (L0.Pt.Alg z) A) ∧
      (∀ (M' : AbsoluteGrothendieck.L0.Mod X), M'.V ≤ M.V → M'.IsFull →
        ∃ π : M'.B →ₗ[ℤ_[p]] M.B, ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) ∧
      ∀ z : Pt M, (∀ c : Fin M.h → ℂ_[p], M.FormHasWeight 1 c → c ∈ Submodule.span ℂ_[p] (Set.range z.c)) ∧
        ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
          (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)),
          Pair p X.ρ M.V act M.ab ∧ IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U ∧
          Bare p M.d M.e M.R act c up U M.T ∧ (∀ j a, c j (toV p a) = form (z.c j) a) ∧ z.Grp act.G

def StepsExist : Prop := ∀ (X : Ctx p) (A : Arith X) (M : AbsoluteGrothendieck.L0.Mod X) (z : Pt M), (L0.Pt.Alg z) A → ∀ k : ℕ,
    ∃ (M' : AbsoluteGrothendieck.L0.Mod X) (z' : Pt M') (s : Step z z'), s.k = k ∧ M'.IsFull ∧ (L0.Pt.Alg z') A ∧ (M.IsFull → s.Stab M.V)

def TransportsAndPairsExist : Prop :=
  (∀ (X X1 : Ctx p) (M : AbsoluteGrothendieck.L0.Mod X) (M1 : AbsoluteGrothendieck.L0.Mod X1) (z : Pt M) (z1 : Pt M1) (y : AbsoluteGrothendieck.L0.Sym M M1) N, y.Lat z z1 N →
    ∃ t : Tr z z1, t.y = y ∧ t.N = N) ∧
  ∀ (X : Ctx p) (M : AbsoluteGrothendieck.L0.Mod X),
    (∀ v : X.F, M.IsFull → (∀ w, w ∈ M.V ↔ v * w * v⁻¹ ∈ M.V) → ∃ y : AbsoluteGrothendieck.L0.Sym M M, y.Conj v) ∧
    (∀ (A : Arith X) (v : X.F) (σ : A.G1), M.IsFull → (∀ w, w ∈ M.V ↔ v * A.ρ1 σ w * v⁻¹ ∈ M.V) →
      ∃ y : AbsoluteGrothendieck.L0.Sym M M, y.σ = σ ∧ ∀ w ∈ M.V, y.φ w = v * A.ρ1 σ w * v⁻¹) ∧
    ∀ z : Pt M,
      (∀ v ∈ M.V, ∀ δ : z.G.De, ∃ t : Tr z z, t.y.Conj v ∧ t.N = 1 ∧ (∀ x, t.γ x = δ.1 x) ∧
        ∀ x, t.map x = δ.1 x + z.β (M.ab v)) ∧
      ∀ (M' M1 M1' : AbsoluteGrothendieck.L0.Mod X) (z' : Pt M') (z1 : Pt M1) (z1' : Pt M1') (s : Step z z') (s1 : Step z1 z1'),
        (∀ (t : Tr z z1) (y' : AbsoluteGrothendieck.L0.Sym M' M1') N', y'.σ = t.y.σ → (∀ v ∈ M'.V, y'.φ v = t.y.φ v) →
          y'.Lat z' z1' N' → s.Blk s1 N' → ∃ t' : Tr z' z1', t'.y = y' ∧ t'.N = N' ∧ s.Compat s1 t t') ∧
        (∀ (y' : AbsoluteGrothendieck.L0.Sym M' M1') N' (n : ℕ), y'.Lat z' z1' N' → s.Blk s1 N' → y'.Lat (s.pt n) (s1.pt n) N') ∧
        ∀ᶠ n in atTop, ∀ (t : Tr z z1) (t' : Tr (s.pt n) (s1.pt n)) (v : X.F), t'.y.Conj v →
          (s.scale n).Compat (s1.scale n) t t' → ∀ x' κ, (s.pt n).Cl x' → (s.scale n).Clu x' κ →
            (s1.scale n).Clu (t'.map x') (t.map κ)

end
end AbsoluteGrothendieck.CrossedProductExtension.L0


namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}
def Cap {X Y : Ctx p} (A : Arith X) (A' : Arith Y) (U : Subgroup X.F) (y0 : X.F) (π : X.F → Y.F) : Prop :=
  IsOpen (U : Set X.F) ∧ y0 ∈ U ∧ ContinuousOn π U ∧ (∀ u ∈ U, ∀ u' ∈ U, π (u * u') = π u * π u') ∧
  (∀ γ : Y.F, ∃ u ∈ U, π u = γ) ∧
  (∀ u ∈ U, π u = 1 ↔ u ∈ (Subgroup.closure {z | ∃ f ∈ U, z = f * y0 * f⁻¹}).topologicalClosure) ∧
  (∀ γ : Y.F, γ ∈ Cusp Y.x ↔ ∃ u ∈ U, u ∈ Cusp X.x ∧ π u = γ) ∧ Y.H0 ≤ X.H0 ∧ A'.G1 ≤ A.G1 ∧
  ∀ (σ : A.G1) (σ' : A'.G1), (σ : padicAbsGaloisGroup p) = σ' → ∀ u ∈ U, A.ρ1 σ u ∈ U ∧ π (A.ρ1 σ u) = A'.ρ1 σ' (π u)
variable (p)

def QuotientByCuspInertia : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 c : Fin X.n) (t : X.F), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) →
    Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧
    ∀ U : Subgroup X.F, IsOpen (U : Set X.F) → U ≤ N → (∃ y0, Cyc y0 = Cyc (t * X.x c * t⁻¹) ⊓ U) ∧
      ∀ y0 : X.F, Cyc y0 = Cyc (t * X.x c * t⁻¹) ⊓ U →
      ∃ (Y : Ctx p) (A' : Arith Y) (π : X.F → Y.F), Cap A A' U y0 π ∧ 3 ≤ Y.n ∧
        ∃ c1 : Fin Y.n, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p Y.ρ (Y.x c1)

def BasicStatement : Prop := ∀ (X Y : Ctx p) (A : Arith X) (A' : Arith Y) (U : Subgroup X.F) (c : Fin X.n)
    (t y0 : X.F) (π : X.F → Y.F), Cyc y0 = Cyc (t * X.x c * t⁻¹) ⊓ U → Cap A A' U y0 π →
    ∀ (V' : Subgroup Y.F) (V : Subgroup X.F) (R : ℕ) (b' : Fin R → V'), IsOpen (V' : Set Y.F) →
      (∀ v, v ∈ V ↔ v ∈ U ∧ π v ∈ V') → IsFreeProPBasis p V' R b' →
      ∃ (q : ℕ) (f : Fin (q + 1) → X.F) (b : Fin (R + (q + 1)) → V), IsOpen (V : Set X.F) ∧
        IsFreeProPBasis p V (R + (q + 1)) b ∧ (∀ i, π (b (Fin.castAdd (q + 1) i)) = b' i) ∧
        (∀ k, (b (Fin.natAdd R k) : X.F) = f k * y0 * (f k)⁻¹) ∧ f 0 = 1 ∧ (∀ k, f k ∈ U) ∧
        ∀ u ∈ U, ∃! k, u * (f k)⁻¹ ∈ V

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers


namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0
noncomputable section
open AbsoluteGrothendieck.CrossedProductTowers (LogFormPullbackAt)
variable (p : ℕ) [Fact p.Prime]

variable {p}

structure Pre0 {X : Ctx p} (A : Arith X) where
  KK : Type
  [iF : Field KK]
  [iR : Algebra (RatFunc (Qb p)) KK]
  [iK : Algebra (Qb p) KK]
  [iT : IsScalarTower (Qb p) (RatFunc (Qb p)) KK]
  E : Subgroup (GroupCrossedProduct A)
  act : E →* RingAut KK
  faith : Function.Injective act
  semi : ∀ (e : E) (s : Qb p),
    act e (algebraMap (Qb p) KK s) = algebraMap (Qb p) KK ((((e : GroupCrossedProduct A).right : A.G1) : padicAbsGaloisGroup p) s)
  cont : ∀ z : KK, ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ e : E, (e : GroupCrossedProduct A).left ∈ N → (((e : GroupCrossedProduct A).right : A.G1) : padicAbsGaloisGroup p) ∈ U → act e z = z
  img : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) → ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ σ ∈ U, ∃ e : E, (e : GroupCrossedProduct A).left ∈ N ∧ (((e : GroupCrossedProduct A).right : A.G1) : padicAbsGaloisGroup p) = σ
  D_closed : IsClosed {d : X.F | CrossedProductTowers.GroupCrossedProduct.inl d ∈ E}
  fixX : ∀ e : E, (e : GroupCrossedProduct A).right = 1 → ∀ r : RatFunc (Qb p),
    act e (algebraMap (RatFunc (Qb p)) KK r) = algebraMap (RatFunc (Qb p)) KK r
  fin : ∃ B : Finset KK, ∀ z : KK, (∀ e : E, (e : GroupCrossedProduct A).right = 1 → act e z = z) →
    z ∈ Submodule.span (RatFunc (Qb p)) (B : Set KK)

attribute [instance] Pre0.iF Pre0.iR Pre0.iK Pre0.iT

structure Pre {X : Ctx p} (A : Arith X) extends Pre0 A where
  ram : ∃ S : Finset (Place (Qb p) KK), ∀ (O : Place (Qb p) KK) (e : E), (e : GroupCrossedProduct A).right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ act e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : E, (d : GroupCrossedProduct A).right = 1 ∧ ∀ z, z ∈ O0.1 ↔ act d z ∈ O.1
  cusp : ∀ O : Place (Qb p) KK, ∃ (c : Fin X.n) (t : X.F), ∀ e : E, (e : GroupCrossedProduct A).right = 1 →
    (∀ z, z ∈ O.1 ↔ act e z ∈ O.1) → (e : GroupCrossedProduct A).left ∈ Cyc (t * X.x c * t⁻¹)

def WeightOneHoms₄ {X : Ctx p} (A : Arith X) (V : Subgroup X.F) : Set (X.F → ℂ_[p]) :=
  {w | ContinuousOn w V ∧ (∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') ∧
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ V,
      A.ρ1 u v ∈ V ∧ w (A.ρ1 u v) = chi p u * (u : padicAbsGaloisGroup p) • w v}

namespace Pre0
open AbsoluteGrothendieck.CrossedProductTowers (IsPadicPower₃ algClosureRootOfUnity)
variable {X : Ctx p} {A : Arith X} (T : Pre0 A)
def D : Subgroup X.F := T.E.comap CrossedProductTowers.GroupCrossedProduct.inl
open Classical in
def a (d : X.F) (z : T.KK) : T.KK := if h : CrossedProductTowers.GroupCrossedProduct.inl d ∈ T.E then T.act ⟨_, h⟩ z else z
def x : T.KK := algebraMap (RatFunc (Qb p)) T.KK RatFunc.X
def M (V : Subgroup X.F) : IntermediateField (RatFunc (Qb p)) T.KK where
  carrier := {z | ∀ d ∈ T.D ⊓ V, T.a d z = z}
  mul_mem' := fun ha hb d hd => by
    have h : CrossedProductTowers.GroupCrossedProduct.inl d ∈ T.E := hd.1
    have h1 := ha d hd
    have h2 := hb d hd
    simp only [a, dif_pos h] at h1 h2 ⊢
    rw [map_mul, h1, h2]
  add_mem' := fun ha hb d hd => by
    have h : CrossedProductTowers.GroupCrossedProduct.inl d ∈ T.E := hd.1
    have h1 := ha d hd
    have h2 := hb d hd
    simp only [a, dif_pos h] at h1 h2 ⊢
    rw [map_add, h1, h2]
  algebraMap_mem' := fun r d hd => by
    have h : CrossedProductTowers.GroupCrossedProduct.inl d ∈ T.E := hd.1
    simp only [a, dif_pos h]
    exact T.fixX ⟨_, h⟩ rfl r
  inv_mem' := fun z ha d hd => by
    have h : CrossedProductTowers.GroupCrossedProduct.inl d ∈ T.E := hd.1
    have h1 := ha d hd
    simp only [a, dif_pos h] at h1 ⊢
    rw [map_inv₀, h1]
def SendsPlaceTo (d : X.F) (O O' : Place (Qb p) T.KK) : Prop := d ∈ T.D ∧ ∀ z, z ∈ O.1 ↔ T.a d z ∈ O'.1
def Par (V : Subgroup X.F) (O : Place (Qb p) T.KK) (t : T.KK) : Prop :=
  t ∈ T.M V ∧ t ≠ 0 ∧ O.1.valuation t < 1 ∧
    ∀ z ∈ T.M V, O.1.valuation z < 1 → O.1.valuation z ≤ O.1.valuation t
def Gen (V : Subgroup X.F) (O : Place (Qb p) T.KK) (ν : X.F) : Prop :=
  (∀ d, d ∈ Cyc ν ↔ d ∈ V ∧ T.SendsPlaceTo d O O) ∧ ∀ (t s : T.KK) (k : ℕ), T.Par V O t →
    O.1.valuation s ^ p ^ k = O.1.valuation t →
    O.1.valuation (T.a ν s / s - algebraMap (Qb p) T.KK (algClosureRootOfUnity p k)) < 1
def IsDifferentialFormOf₂ (V : Subgroup X.F) (w : X.F → ℂ_[p]) (g : T.KK) : Prop :=
  ∃ (h : ℕ) (c : Fin h → ℂ_[p]) (P : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p V fun v => P v i) ∧
    (∀ v ∈ V, w v = form c (P v)) ∧ LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g]
def Frm (V : Subgroup X.F) : Set T.KK := {g | ∃ w ∈ WeightOneHoms₄ A V, T.IsDifferentialFormOf₂ V w g}
def KY (V : Subgroup X.F) : IntermediateField (Qb p) T.KK :=
  IntermediateField.adjoin (Qb p) {z | ∃ g ∈ T.Frm V, ∃ g' ∈ T.Frm V, z = g / g'}
def Tower : Prop := ∀ z : T.KK, ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ z ∈ T.KY V
def Br : Prop := ∃ (O : Place (Qb p) T.KK) (d : X.F), d ≠ 1 ∧ T.SendsPlaceTo d O O
def RepresentsBranchPointsOverCusp₂ (V : Subgroup X.F) (y : X.F) (B : Finset (Place (Qb p) T.KK)) (h : Place (Qb p) T.KK → ℤ_[p]) : Prop :=
  (∀ O ∈ B, ∃ ν, ∃ v ∈ V, T.Gen V O ν ∧ ν ≠ 1 ∧ IsPadicPower₃ p (v * y * v⁻¹) (h O) ν) ∧
  (∀ O ∈ B, ∀ O' ∈ B, ∀ d ∈ V, T.SendsPlaceTo d O O' → O = O') ∧
  ∀ O ν, ∀ v ∈ V, T.Gen V O ν → ν ≠ 1 → ν ∈ Cyc (v * y * v⁻¹) → ∃ O0 ∈ B, ∃ d ∈ V, T.SendsPlaceTo d O0 O
def Lam (V : Subgroup X.F) (la : ℤ_[p]) : Prop :=
  ∀ (c : Fin X.n) (t : X.F) B h, T.RepresentsBranchPointsOverCusp₂ V (t * X.x c * t⁻¹) B h →
    ∑ O ∈ B, h O = (V.relIndex (Cyc (t * X.x c * t⁻¹)) : ℤ_[p]) * la
end Pre0

variable (p)
def GaloisTheoryStatement : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre0 A) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    FiniteDimensional (RatFunc (Qb p)) (T.M V) ∧ IsGalois (T.M V) T.KK ∧
    (∀ γ : T.KK ≃ₐ[T.M V] T.KK, ∃! d : X.F, d ∈ T.D ⊓ V ∧ ∀ z, γ z = T.a d z) ∧
    (∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → V' ≤ V →
      Module.finrank (RatFunc (Qb p)) (T.M V') =
        (T.D ⊓ V').relIndex (T.D ⊓ V) * Module.finrank (RatFunc (Qb p)) (T.M V)) ∧
    (∀ z : T.KK, ∃ V' : Subgroup X.F, IsOpen (V' : Set X.F) ∧ z ∈ T.M V') ∧
    (∀ O : Place (Qb p) T.KK, (∃ t, T.Par V O t) ∧ ∃! ν, T.Gen V O ν) ∧
    (∀ O O' : Place (Qb p) T.KK, (∀ z ∈ T.M V, z ∈ O.1 ↔ z ∈ O'.1) ↔ ∃ d ∈ V, T.SendsPlaceTo d O O') ∧
    ∀ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC),
      (∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) → isAlgebraicOverSubfield G.FF (io T.x) →
      ∃ q : G.De → X.F, G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ z, σ.1 (io z) = io (T.a (q σ) z)

def DifferentialOfCharacter : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) →
    (∀ w ∈ WeightOneHoms₄ A V, (∃! g, T.IsDifferentialFormOf₂ V w g) ∧ ∀ g, T.IsDifferentialFormOf₂ V w g →
      (∀ (h : ℕ) (c : Fin h → ℂ_[p]) (P : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p V fun v => P v i) →
        (∀ v ∈ V, w v = form c (P v)) → LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g]) ∧
      (∃ g0 : T.M V, (g0 : T.KK) = g ∧ ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        (g0 = 0 ∨ (-1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b g0 ∧ (w ν = 0 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b g0))) ∧
        algebraMap (Qb p) ℂ_[p] (placeResidue b g0) = w ν) ∧
      (∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → V' ≤ V → w ∈ WeightOneHoms₄ A V' ∧ T.IsDifferentialFormOf₂ V' w g) ∧
      (∀ w' ∈ WeightOneHoms₄ A V, ∀ g', T.IsDifferentialFormOf₂ V w' g' → ∀ s : Qb p,
        (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ WeightOneHoms₄ A V ∧
        T.IsDifferentialFormOf₂ V (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) (g + algebraMap (Qb p) T.KK s * g')) ∧
      ∀ (e : T.E) (V' : Subgroup X.F) (w' : X.F → ℂ_[p]) (Dx : Derivation (Qb p) T.KK T.KK), Dx T.x = 1 →
        (∀ v v', CrossedProductTowers.GroupCrossedProduct.inl v' = (e : GroupCrossedProduct A) * CrossedProductTowers.GroupCrossedProduct.inl v * (e : GroupCrossedProduct A)⁻¹ →
          (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p (e : GroupCrossedProduct A).right * (((e : GroupCrossedProduct A).right : A.G1) : padicAbsGaloisGroup p) • w v) →
        w' ∈ WeightOneHoms₄ A V' ∧ T.IsDifferentialFormOf₂ V' w' (T.act e g * Dx (T.act e T.x))) ∧
    ∃ Dx : Derivation (Qb p) T.KK T.KK, Dx T.x = 1 ∧ ∀ z : T.M V, Dx z = (dx (Qb p) (T.M V) z : T.M V)

def GaussPointLambdaExists : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    (∀ (c : Fin X.n) (t : X.F), ∃ B h, T.RepresentsBranchPointsOverCusp₂ V (t * X.x c * t⁻¹) B h) ∧ (∃! la, T.Lam V la) ∧
    ∀ la, T.Lam V la →
      (∀ (V' : Subgroup X.F) (la' : ℤ_[p]), IsOpen (V' : Set X.F) → V' ≤ V → T.Lam V' la' →
        (V'.relIndex V : ℤ_[p]) * la' = ((T.D ⊓ V').relIndex (T.D ⊓ V) : ℤ_[p]) * la) ∧
      (la ≠ 0 → IsOpen (T.D : Set X.F) ∧
        ∀ (V' : Subgroup X.F) (la' : ℤ_[p]), IsOpen (V' : Set X.F) → T.Lam V' la' → la' ≠ 0)

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers


namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Pnt_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre0 A),
    (∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∃ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F)
      (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
      (D : Fin n → G.CC → G.CC),
      (∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) ∧ io T.x ∉ G.C' ∧
      io T.x ∈ L ∧ isLogDerivations (G.ext hL) D ∧
      G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ z, σ.1 (io z) = io (T.a (q σ) z)) ∧
    ∀ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC),
      (∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) → io T.x ∉ G.C' →
      (∀ (m : ℕ) (a : Fin m → ℂ_[p]) (g : Fin m → T.KK), LinearIndependent (Qb p) g →
        ∑ i, G.io (a i) * io (g i) = 0 → a = 0) ∧
      ∀ (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
        (D : Fin n → G.CC → G.CC), io T.x ∈ L → isLogDerivations (G.ext hL) D → (∃ k, D k (io T.x) ≠ 0) ∧
        (∀ B : Finset T.KK, ∃ (L' : Subfield G.CC) (x1 : G.CC) (F' : Polynomial G.CC)
          (hL' : GaussFieldAbelConverse.GenOver G.FF L' x1 F') (D' : Fin n → G.CC → G.CC), L ≤ L' ∧ (∀ z ∈ B, io z ∈ L') ∧
          isLogDerivations (G.ext hL') D' ∧ ∀ k, ∀ s ∈ L, D' k s = D k s) ∧
        (∀ (L' : Subfield G.CC) (x1 : G.CC) (F' : Polynomial G.CC) (hL' : GaussFieldAbelConverse.GenOver G.FF L' x1 F')
          (D' : Fin n → G.CC → G.CC), isLogDerivations (G.ext hL') D' → ∀ k, ∀ s ∈ L, s ∈ L' → D' k s = D k s) ∧
        ∀ (Dx : Derivation (Qb p) T.KK T.KK), Dx T.x = 1 → ∀ z, io z ∈ L → ∀ k, D k (io z) = io (Dx z) * D k (io T.x)

def Cus_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    (∀ (c c' : Fin X.n) (t t' d : X.F), d ≠ 1 → d ∈ Cyc (t * X.x c * t⁻¹) → d ∈ Cyc (t' * X.x c' * t'⁻¹) →
      c = c' ∧ t⁻¹ * t' ∈ Cyc (X.x c)) ∧
    ∃ (N : ℕ) (c : Fin N → Fin X.n) (t : Fin N → X.F),
      (∀ (c0 : Fin X.n) (t0 : X.F), ∃! i, c i = c0 ∧ ∃ v ∈ V, ∃ s ∈ Cyc (X.x c0), t0 = v * t i * s) ∧
      ∀ y : Fin N → X.F, (∀ i, y i = (t i * X.x (c i) * (t i)⁻¹) ^ V.relIndex (Cyc (t i * X.x (c i) * (t i)⁻¹))) →
        (∀ i, Cyc (y i) = Cyc (t i * X.x (c i) * (t i)⁻¹) ⊓ V) ∧
        (∀ l, IsHom p V l → ∑ i, l (y i) = 0) ∧
        ∀ r : Fin N → ℤ_[p], ∑ i, r i = 0 → (∃ l, IsHom p V l ∧ ∀ i, l (y i) = r i) ∧
          ∃ w ∈ WeightOneHoms₄ A V, ∀ i, w (y i) = GaussFieldAbelConverse.zc p (r i)

def ConjugationStatement : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (f : GroupCrossedProduct A), ∃ (T' : Pre A) (φ : T.KK ≃+* T'.KK),
    (∀ s : Qb p, φ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK (((f.right : A.G1) : padicAbsGaloisGroup p) s)) ∧
    φ T.x = T'.x ∧ (∀ e : GroupCrossedProduct A, f * e * f⁻¹ ∈ T'.E ↔ e ∈ T.E) ∧
    (∀ (e : T.E) (e' : T'.E), (e' : GroupCrossedProduct A) = f * e * f⁻¹ → ∀ z, T'.act e' (φ z) = φ (T.act e z)) ∧
    (∀ (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]), IsOpen (V : Set X.F) →
      (∀ v v', CrossedProductTowers.GroupCrossedProduct.inl v' = f * CrossedProductTowers.GroupCrossedProduct.inl v * f⁻¹ →
        (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p f.right * ((f.right : A.G1) : padicAbsGaloisGroup p) • w v) →
      IsOpen (V' : Set X.F) ∧ (w' ∈ WeightOneHoms₄ A V' ↔ w ∈ WeightOneHoms₄ A V) ∧ ∀ g, T'.IsDifferentialFormOf₂ V' w' (φ g) ↔ T.IsDifferentialFormOf₂ V w g) ∧
    (T.Tower → T'.Tower) ∧ (T.Br → T'.Br)

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers


namespace AbsoluteGrothendieck.CrossedProductExtension.W77
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def cj {X : Ctx p} {A : Arith X} (e : GroupCrossedProduct A) (v : X.F) : X.F := e.left * A.ρ1 e.right v * e.left⁻¹
abbrev gl {X : Ctx p} {A : Arith X} (e : GroupCrossedProduct A) : padicAbsGaloisGroup p := ((e.right : A.G1) : padicAbsGaloisGroup p)

end
end AbsoluteGrothendieck.CrossedProductExtension.W77


namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section
variable {X : Ctx p} {A : Arith X}
def IsEmbeddingOverAlgClosure₄ (T : Pre0 A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) : Prop :=
  ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)
def IsPt (T : Pre0 A) (V : Subgroup X.F) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F) : Prop :=
  IsEmbeddingOverAlgClosure₄ T G io ∧ io T.x ∉ G.C' ∧ isAlgebraicOverSubfield G.FF (io T.x) ∧
    G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ a, σ.1 (io a) = io (T.a (q σ) a)
end
variable (p)

def PerfectnessStatement : Prop := ∀ (X : Ctx p) (_ : Arith X) (M : AbsoluteGrothendieck.L0.Mod X), 2 ≤ X.n → M.IsFull → M.Perfect

end
end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints


namespace AbsoluteGrothendieck.CrossedProductExtension.W80
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def StepZeroStatement : Prop := ∀ (X : Ctx p) (M M' : AbsoluteGrothendieck.L0.Mod X) (z : Pt M) (π : M'.B →ₗ[ℤ_[p]] M.B), M'.V = M.V →
    (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) →
    (∃ (z' : Pt M') (s : Step z z'), s.k = 0 ∧ s.π = π) ∧
    ∀ A : Arith X, (L0.Pt.Alg z) A → (∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M'.V, M'.ab v = 0 → M'.ab (A.ρ1 u v) = 0) →
      ∃ (z' : Pt M') (s : Step z z'), s.k = 0 ∧ s.π = π ∧ (L0.Pt.Alg z') A

end
end AbsoluteGrothendieck.CrossedProductExtension.W80


namespace AbsoluteGrothendieck.CrossedProductExtension.W77
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.L0 (ChowFormGenusZero)
variable (p : ℕ) [Fact p.Prime]

structure In : Prop where
  ex : GaussPointExistence₃ p
  emb : L0.EmbeddingStatement p
  hy : EtaExistsUnique p
  hyN : EtaEmbeddingNaturality p
  fld : EtaBoundByIndex p
  cl : ClassesOfPoint p
  stepEx : StepsExist p
  step : StepProperties p
  nc : FamilyContainsLevel p
  tr : TransportPreservesMultiplicity p
  pair : TransportsAndPairsExist p
  cof : CofinalityStatement p
  r1 : LevelEtaRankOne p
  ab : AbelRelationGenusZero p
  chow : ChowFormGenusZero p
  hi : OldEtaComponentsGrowthBound p
  x2 : OldEtaComponentsExtensionBound p
  gi : DeterminantFactorization.SurfaceSubgroupFirstProperty p
  w1 : DeterminantFactorization.WeightOneHomWithCusps p
  hii : DeterminantFactorization.WeightOneFixedVector p
  pl : PencilGaussBound p
  link : ChowFormSupportEq p
  pts : ChowFormHyperplanePoints p
  dim : ChowFormSupportDimLeOne p
  gen : CrossedProductTowers.GenericPointStatement₅ p
  cpt : BoundedFamilyUltralimitExists p
  lim : LimitProperties p
  gal : CrossedProductTowers.GaloisTheoryStatement p
  om : DifferentialOfCharacter p
  pnt : Pnt_Cut p
  cuspCondition₂ : Cus_Cut p
  perf : TowerFormsPoints.PerfectnessStatement p
  rank : TowerFormsPoints.RankFormula p
  tw : AbsoluteGrothendieck.W77.TwistedConjugationAction p
  finL : AbsoluteGrothendieck.W77.FiniteSetInFiniteExtension p

variable {p}
def StabilisersInCuspGroups₄ {X : Ctx p} {A : Arith X} (T : Pre0 A) : Prop :=
  ∀ O : Place (Qb p) T.KK, ∃ (c : Fin X.n) (t : X.F), ∀ e : T.E, (e : GroupCrossedProduct A).right = 1 →
    (∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) → (e : GroupCrossedProduct A).left ∈ Cyc (t * X.x c * t⁻¹)
variable (p)

def CuspCondition : Prop := ∀ (X : Ctx p) (A : Arith X), NoStableNoncuspidalClass p X.ρ X.x → ∀ T : Pre0 A, StabilisersInCuspGroups₄ T

end
end AbsoluteGrothendieck.CrossedProductExtension.W77


namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology
noncomputable section
open AbsoluteGrothendieck.L0 (FunAuxiliaryStatement GenusZeroSectionGivesBlock RankAdditivity)
variable (p : ℕ) [Fact p.Prime]

structure In : Prop where
  ex : GaussPointExistence₃ p
  hy : EtaExistsUnique p
  fn : FunAuxiliaryStatement p
  cl : ClassesOfPoint p
  pt : GenusZeroSectionGivesBlock p
  add : RankAdditivity p
  stepEx : StepsExist p
  step : StepProperties p
  nc : FamilyContainsLevel p
  r1 : LevelEtaRankOne p
  ab : AbelRelationGenusZero p
  ax : GaussFieldAbelConverse.AxFixedFieldsTwistedInvariants
  res : GaussFieldAbelConverse.RestrictionStatement
  ker : GaussFieldAbelConverse.DerivationKernelConstants
  gi : DeterminantFactorization.SurfaceSubgroupFirstProperty p
  gal : CrossedProductTowers.GaloisTheoryStatement p
  om : DifferentialOfCharacter p
  lam : GaussPointLambdaExists p
  cap : QuotientByCuspInertia p
  bas : BasicStatement p
  h1 : GaussFieldAbelConverse.TateTwistH1VanishingCp
  o1 : SenSplittingMarkedGroup.galoisDataGivesSenOperator
  pnt : Pnt_Cut p
  cuspCondition₂ : Cus_Cut p
  conj : ConjugationStatement p

variable {p}
section
variable {X : Ctx p} {A : Arith X}
def OmZ (T : Pre0 A) {M : AbsoluteGrothendieck.L0.Mod X} (z : Pt M) (g : Fin (M.d + 1) → T.KK) : Prop :=
  ∀ j, T.IsDifferentialFormOf₂ M.V (fun v => form (z.c j) (M.ab v)) (g j)
def Gens (T : Pre0 A) (V : Subgroup X.F) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) : Prop :=
  IsOpen (U : Set (padicInertiaSubgroup p)) ∧ (∀ b ∈ B, b ∈ T.M V) ∧
  (∀ a ∈ T.M V, a ∈ IntermediateField.adjoin (Qb p) (B : Set T.KK)) ∧
  ∀ u ∈ U, ∃ e : T.E, (e : GroupCrossedProduct A).left ∈ V ∧ (((e : GroupCrossedProduct A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
    ∀ b ∈ B, T.act e b = b
def Two (T : Pre0 A) (N : Subgroup X.F) : Prop :=
  ∃ g ∈ T.Frm N, ∃ g' ∈ T.Frm N, LinearIndependent (Qb p) ![g, g']
end
variable (p)

def AlgebraicFormsSpan : Prop := ∀ (X : Ctx p) (A : Arith X) (M : AbsoluteGrothendieck.L0.Mod X) (z : Pt M), (L0.Pt.Alg z) A →
    (∀ j, (fun v => form (z.c j) (M.ab v)) ∈ WeightOneHoms₄ A M.V) ∧ ∀ w ∈ WeightOneHoms₄ A M.V,
      (M.IsFull ∨ ∀ v ∈ M.V, M.ab v = 0 → w v = 0) → ∃ a : Fin (M.d + 1) → Qb p,
        ∀ v ∈ M.V, w v = ∑ j, algebraMap (Qb p) ℂ_[p] (a j) * form (z.c j) (M.ab v)

def GeneratorsOpenStabiliser : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre0 A) (V : Subgroup X.F) (B0 : Finset T.KK),
    IsOpen (V : Set X.F) → (∀ b ∈ B0, b ∈ T.M V) → ∃ B U, B0 ⊆ B ∧ Gens T V B U
def HyperplanePointGivesBlock : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M : AbsoluteGrothendieck.L0.Mod X) (z : Pt M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC),
    (L0.Pt.Alg z) A → OmZ T.toPre0 z g → g ≠ 0 → Gens T.toPre0 M.V B U → z.Grp U → IsEmbeddingOverAlgClosure₄ T.toPre0 z.G io → ∑ j, z.G.θ j * io (g j) = 0 →
    ∃ (x : z.G.CC) (q : z.G.De → X.F), z.Cl x ∧ IsPt T.toPre0 M.V z.G io q ∧
      z.eta x = - z.G.hy (fun δ => M.ab (q δ)) ∧
      ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → (∀ b ∈ B, σ (io b) = io b) →
        ∃ e : T.E, (e : GroupCrossedProduct A).left ∈ M.V ∧ (((e : GroupCrossedProduct A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
          (∀ a, σ (io a) = io (T.act e a)) ∧ z.G.io (chi p u) * σ x - x = - z.β (M.ab (e : GroupCrossedProduct A).left)

end
end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints


namespace AbsoluteGrothendieck.CrossedProductExtension.L1
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (p)

variable {p}
def IsClassOfPoint₃ {X : Ctx p} {A : Arith X} (T : Pre0 A) {M : AbsoluteGrothendieck.L0.Mod X} (z : Pt M) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p))
    (io : T.KK →+* z.G.CC) (x : z.G.CC) (q : z.G.De → X.F) : Prop :=
  z.Cl x ∧ IsPt T M.V z.G io q ∧ z.eta x = - z.G.hy (fun δ => M.ab (q δ)) ∧
    ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → (∀ b ∈ B, σ (io b) = io b) →
      ∃ e : T.E, (e : GroupCrossedProduct A).left ∈ M.V ∧ (((e : GroupCrossedProduct A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
        (∀ a, σ (io a) = io (T.act e a)) ∧ z.G.io (chi p u) * σ x - x = - z.β (M.ab (e : GroupCrossedProduct A).left)
variable (p)

def TowerHasBranchPoint : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 : Fin X.n), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → 2 ≤ X.n →
    NoStableNoncuspidalClass p X.ρ X.x → ∃ T : Pre A, T.Tower ∧ T.Br

end
end AbsoluteGrothendieck.CrossedProductExtension.L1


namespace AbsoluteGrothendieck.CrossedProductExtension.L1
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology
noncomputable section
open AbsoluteGrothendieck.L1 (yB)
variable (p : ℕ) [Fact p.Prime]

def CuspClassesMultiplicityOne : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 c : Fin X.n) (t : X.F),
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) →
    ∃ N0 : Subgroup X.F, IsOpen (N0 : Set X.F) ∧ ∀ U : Subgroup X.F, IsOpen (U : Set X.F) → U ≤ N0 →
    ∃ (y : X.F) (M : AbsoluteGrothendieck.L0.Mod X) (z : Pt M) (q : ℕ) (f : Fin (q + 1) → X.F)
      (α : Fin (q + 1) → Fin (M.d + 1) → ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p)), M.V ≤ U ∧ y ∈ M.V ∧
      Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U ∧ (L0.Pt.Alg z) A ∧
      (∀ u ∈ U, u * y * u⁻¹ ∈ M.V ∧ M.ab (u * y * u⁻¹) = 0) ∧
      (∀ w ∈ WeightOneHoms₄ A U, w y = 0 → ∀ v ∈ M.V, M.ab v = 0 → w v = 0) ∧
      f 0 = 1 ∧ (∀ i, f i ∈ U) ∧ (∀ u ∈ U, ∃! i, u * (f i)⁻¹ ∈ M.V) ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      (∀ i, z.m (∑ j, z.G.θ j * z.G.io (α i j)) = 1 ∧
        ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ v ∈ M.V,
          v * X.ρ σ (f i * y * (f i)⁻¹) * v⁻¹ ∈ Cyc (f i * y * (f i)⁻¹) → ∀ j, form (z.c j) (M.ab v) =
            α i j - chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • α i j) ∧
      (∀ i i', Eqv z.β (∑ j, z.G.θ j * z.G.io (α i j)) (∑ j, z.G.θ j * z.G.io (α i' j)) → i = i') ∧
      ∀ x, z.Cl x → z.eta x = 0 → ∃ i, Eqv z.β (∑ j, z.G.θ j * z.G.io (α i j)) x

def HyperplaneClassEigensectionValues : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (M : AbsoluteGrothendieck.L0.Mod X) (z : Pt M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC) (x : z.G.CC)
    (q : z.G.De → X.F), (L0.Pt.Alg z) A → OmZ T.toPre0 z g → g ≠ 0 → Gens T.toPre0 M.V B U → z.Grp U →
    ∑ j, z.G.θ j * io (g j) = 0 → IsClassOfPoint₃ T.toPre0 z B U io x q → ∀ k, ∃ w ∈ z.K x, ∀ i, yB z w i = - z.eta x i k

end
end AbsoluteGrothendieck.CrossedProductExtension.L1


namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.W77 (NonprincipalUltrafilter cH form_smul sc scS)
variable {p : ℕ} [Fact p.Prime]

export _root_.AbsoluteGrothendieck.W77 (NonprincipalUltrafilter form_smul sc scS cH)
export AbsoluteGrothendieck.CrossedProductExtension.W77 (cj gl)

structure Sc {X : Ctx p} (A : Arith X) where
  M : ℕ → AbsoluteGrothendieck.L0.Mod X
  z : ∀ l, Pt (M l)
  s : ∀ l, Step (z l) (z (l + 1))
  full : ∀ l, (M l).IsFull
  kpos : ∀ l, 1 ≤ (s l).k
  alg : ∀ l, (L0.Pt.Alg (z l)) A
  lev0 : (z 0).Level
  E0 : Subgroup (GroupCrossedProduct A)
  U0 : Subgroup (padicAbsGaloisGroup p)
  U0_open : IsOpen (U0 : Set (padicAbsGaloisGroup p))
  mem0 : ∀ e : GroupCrossedProduct A, e ∈ E0 ↔ e.left ∈ (M 0).V ∧ gl e ∈ U0
  N : ∀ l, GroupCrossedProduct A → Matrix (Fin ((M l).d + 1)) (Fin ((M l).d + 1)) ℂ_[p]
  N_int : ∀ l, ∀ e ∈ E0, ∀ i j, ‖N l e i j‖ ≤ 1
  N_eq : ∀ l, ∀ e ∈ E0, ∀ v ∈ (M l).V, cj e v ∈ (M l).V ∧ ∀ i, form ((z l).c i) ((M l).ab (cj e v)) =
    chi p (gl e) * ∑ j, N l e i j * gl e • form ((z l).c j) ((M l).ab v)
  N_zero : ∀ e ∈ E0, N 0 e = 1
  N_blk : ∀ l, ∀ e ∈ E0, (s l).Blk (s l) (N (l + 1) e)
  n3 : ∀ l, L1.N3 X (M l).V

namespace Sc
variable {X : Ctx p} {A : Arith X} (S : Sc A)
abbrev V (l : ℕ) : Subgroup X.F := (S.M l).V
abbrev J (l : ℕ) : Type := Fin ((S.M l).d + 1)
abbrev C (l : ℕ) : Type := (S.z l).G.CC
abbrev k (l : ℕ) : ℕ := (S.s l).k
def ι0 : ∀ l, S.J 0 → S.J l
  | 0 => id
  | l + 1 => fun j => (S.s l).ι (ι0 l j)
def φ0 : ∀ l, S.C 0 →+* S.C l
  | 0 => RingHom.id _
  | l + 1 => (S.s l).φ.comp (φ0 l)
def nv (l : ℕ) (e : GroupCrossedProduct A) (y : S.J l → S.C 0) : S.J l → S.C 0 := ((S.N l e).map (S.z 0).G.io) *ᵥ y
abbrev nF (l : ℕ) (v : X.F) (y : S.J l → S.C 0) : S.J l → S.C 0 := S.nv l (CrossedProductTowers.GroupCrossedProduct.inl v) y
end Sc

structure Ap {X : Ctx p} (A : Arith X) extends Sc A where
  e : ℕ → ∀ l, Fin ((M l).d + 1) → ℕ
  e0 : ∀ t j, e t 0 j = 0
  eι : ∀ t l j, e t (l + 1) ((s l).ι j) = e t l j
  big : ∀ t l j, j ∉ Set.range (s l).ι → t ≤ e t (l + 1) j
  same : ∀ t l j j', j ∉ Set.range (s l).ι → j' ∉ Set.range (s l).ι → e t (l + 1) j = e t (l + 1) j'

namespace Ap
variable {X : Ctx p} {A : Arith X} (Φ : Ap A)
abbrev zt (t l : ℕ) : Pt (Φ.M l) := sc (Φ.z l) (Φ.e t l)
abbrev st (t l : ℕ) : Step (Φ.zt t l) (Φ.zt t (l + 1)) := scS (Φ.s l) (Φ.e t l) (Φ.e t (l + 1)) (Φ.eι t l)
end Ap

open Classical in
structure Fam {X : Ctx p} (A : Arith X) extends Ap A where
  lev : ∀ t l, (toAp.zt t l).Level
  fine : ∀ t l : ℕ, ∃ μ C : ℝ, μ ≤ (p : ℝ) ^ (-(t : ℝ)) ∧ (toAp.st t l).Fine μ C
  hi : ∀ t l x', (toAp.zt t (l + 1)).Cl x' → ∀ i j,
    ‖(toAp.zt t (l + 1)).eta x' i ((s l).ι j)‖ ≤ (p : ℝ) ^ (((s l).k : ℝ) + cH (M l))
  pair : ∀ t l (T : Tr (toAp.zt t l) (toAp.zt t l)) (T' : Tr (toAp.zt t (l + 1)) (toAp.zt t (l + 1))) (v : X.F),
    T'.y.Conj v → (toAp.st t l).Compat (toAp.st t l) T T' → ∀ x' κ, (toAp.zt t (l + 1)).Cl x' →
      (toAp.st t l).Clu x' κ → (toAp.st t l).Clu (T'.map x') (T.map κ)
  n : ℕ → ℕ
  rep : ∀ l, Fin (n l) → ℕ → (z l).G.CC
  reps : ∀ l, ∀ᶠ t in NonprincipalUltrafilter, Function.Injective (fun x => rep l x t) ∧
    (toAp.zt t l).Reps (Finset.univ.image fun x => rep l x t)
  rep0 : ∀ x t, rep 0 x t = rep 0 x 0
  m : ∀ l, Fin (n l) → ℕ
  hm : ∀ l x, ∀ᶠ t in NonprincipalUltrafilter, (toAp.zt t l).m (rep l x t) = m l x
  par : ∀ l, Fin (n (l + 1)) → Fin (n l)
  clu : ∀ l, Fin (n (l + 1)) → (M l).B
  limitVector_eventually : ∀ l x', ∀ᶠ t in NonprincipalUltrafilter,
    (toAp.st t l).Clu (rep (l + 1) x' t) (rep l (par l x') t + show (z l).G.CC from (toAp.zt t l).β (clu l x'))

namespace Fam
variable {X : Ctx p} {A : Arith X} (Φ : Fam A)
abbrev I (l : ℕ) : Type := Fin (Φ.n l)
def x0 (x : Φ.I 0) : Φ.C 0 := Φ.rep 0 x 0
def ancestorZero : ∀ l, Φ.I l → Φ.I 0
  | 0 => id
  | l + 1 => fun x => ancestorZero l (Φ.par l x)
def et (l : ℕ) (x : Φ.I l) (t : ℕ) (i : Fin (Φ.M l).h) (b : Φ.J 0) : Φ.C l :=
  (Φ.zt t l).eta (Φ.rep l x t) i (Φ.ι0 l b)
def Y (l : ℕ) (x : Φ.I l) (t : ℕ) (j : Φ.J l) (b : Φ.J 0) : Φ.C l :=
  (Φ.z l).G.frm ((Φ.z l).c j) fun i => Φ.et l x t i b
def LevelZeroCoordinates (x : Φ.I 0) (a b : Φ.J 0) : Φ.C 0 := (Φ.z 0).E (Φ.x0 x) a b
def PointTendsTo₇ (l : ℕ) (x : Φ.I l) (y : Φ.J l → Φ.C 0) : Prop :=
  ∀ b j j', Tendsto (fun t => Φ.Y l x t j b * Φ.φ0 l (y j') - Φ.Y l x t j' b * Φ.φ0 l (y j)) NonprincipalUltrafilter (𝓝 0)
def IsVisiblePoint₄ (l : ℕ) (x : Φ.I l) (a : Φ.J 0) : Prop :=
  ∀ᶠ t in NonprincipalUltrafilter, (Φ.zt t l).IsVisible₂ fun j => (Φ.zt t l).E (Φ.rep l x t) j (Φ.ι0 l a)
def VisiblePointLimits₃ (a : Φ.J 0) (l : ℕ) : Set (Φ.J l → Φ.C 0) := {y | y (Φ.ι0 l a) = 1 ∧ ∃ x, Φ.IsVisiblePoint₄ l x a ∧ Φ.PointTendsTo₇ l x y}
def Chain (a : Φ.J 0) (y : ∀ l, Φ.J l → Φ.C 0) : Prop :=
  ∀ l, y l ∈ Φ.VisiblePointLimits₃ a l ∧ ∀ j, y (l + 1) ((Φ.s l).ι j) = y l j
def Cov (T : Pre0 A) (τ : T.KK →+* Φ.C 0) (σ : (Φ.z 0).G.De) (d : X.F) : Prop :=
  d ∈ T.D ∧ ∀ u, σ.1 (τ u) = τ (T.a d u)
end Fam

end
end AbsoluteGrothendieck.CrossedProductExtension.LevelTower


namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.LevelTower (IsEv SmallSubgroupCleanQuotientRankGeThree)
variable (p : ℕ) [Fact p.Prime]

structure In : Prop where
  ex : GaussPointExistence₃ p
  emb : L0.EmbeddingStatement p
  hy : EtaExistsUnique p
  hyN : EtaEmbeddingNaturality p
  fld : EtaBoundByIndex p
  cl : ClassesOfPoint p
  stepEx : StepsExist p
  step : StepProperties p
  nc : FamilyContainsLevel p
  tr : TransportPreservesMultiplicity p
  pair : TransportsAndPairsExist p
  cof : CofinalityStatement p
  r1 : LevelEtaRankOne p
  ab : L1.AbelRelationAnyGenus p
  chow : L1.ChowFormAnyGenus p
  n3 : SmallSubgroupCleanQuotientRankGeThree p
  hi : OldEtaComponentsGrowthBound p
  x2 : OldEtaComponentsExtensionBound p
  gi : DeterminantFactorization.SurfaceSubgroupFirstProperty p
  w1 : DeterminantFactorization.WeightOneHomWithCusps p
  hii : DeterminantFactorization.WeightOneFixedVector p
  pl : PencilGaussBound p
  link : ChowFormSupportEq p
  pts : ChowFormHyperplanePoints p
  dim : ChowFormSupportDimLeOne p
  gen : CrossedProductTowers.GenericPointStatement₅ p
  cpt : BoundedFamilyUltralimitExists p
  lim : LimitProperties p
  gal : CrossedProductTowers.GaloisTheoryStatement p
  om : DifferentialOfCharacter p
  pnt : Pnt_Cut p
  cuspCondition₂ : Cus_Cut p
  perf : TowerFormsPoints.PerfectnessStatement p
  rank : TowerFormsPoints.RankFormula p
  tw : AbsoluteGrothendieck.LevelTower.TwistedConjugationAction p
  finL : AbsoluteGrothendieck.LevelTower.FiniteSetInFiniteExtension p

variable {p}
def Free {X : Ctx p} {A : Arith X} (Φ : Fam A) (y : ∀ l, Φ.J l → Φ.C 0) : Prop :=
  ∀ v ∈ Φ.V 0, (∀ l, Φ.nF l v (y l) = y l) → v = 1
def PP {X : Ctx p} {A : Arith X} (Φ : Fam A) (a : Φ.J 0) (T : Pre0 A) (f : ∀ l, Φ.J l → T.KK)
    (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F) : Prop :=
  (∃ m1, ∀ m, m1 ≤ m → ∀ x : Φ.I m, Φ.PointTendsTo₇ m x (fun j => τ (f m j)) →
    (Φ.z 0).eta (Φ.x0 (Φ.ancestorZero m x)) = - (Φ.z 0).G.hy fun δ => (Φ.M 0).ab (q δ)) ∧
  ∃ x : Φ.I 0, Φ.LevelZeroCoordinates x a a ≠ 0 ∧ ∀ i,
    (∀ j b, (Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) =
      - Φ.LevelZeroCoordinates x a b * τ (f i j)) ∧
    ∀ 𝒴 : ContinuousPadicComplexHoms p (Φ.V i) →ₗ[ℂ_[p]] Φ.C 0, IsEv (Φ.z i) (fun j => τ (f i j)) 𝒴 →
      ∀ (l : X.F → ℤ_[p]) (φ : ContinuousPadicComplexHoms p (Φ.V i)), IsHom p (Φ.V i) l →
        (∀ v : Φ.V i, (φ : Φ.V i → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l v)) →
        ∀ b, (Φ.z 0).G.hy (fun δ => ![l (q δ)]) 0 b = - Φ.LevelZeroCoordinates x a b * 𝒴 φ

end
end AbsoluteGrothendieck.CrossedProductExtension.LevelTower


namespace AbsoluteGrothendieck.CrossedProductExtension.W82
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology
noncomputable section
open AbsoluteGrothendieck.L0 (BaseChangeStatement ClassDuality EigenvectorStatement)
open AbsoluteGrothendieck.TowerFormsPoints (CentraliserProperties PadicPowers)
variable {p : ℕ} [Fact p.Prime]
section
open AbsoluteGrothendieck.W82 (CuspCocycleIsCoboundary IsCuspGeneratorAtLevel lin)
variable {X : Ctx p} {A : Arith X}

abbrev gl (e : GroupCrossedProduct A) : padicAbsGaloisGroup p := ((e.right : A.G1) : padicAbsGaloisGroup p)
def Trn (f : GroupCrossedProduct A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) : Prop :=
  ∀ v v', CrossedProductTowers.GroupCrossedProduct.inl v' = f * CrossedProductTowers.GroupCrossedProduct.inl v * f⁻¹ →
    (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p (gl f) * gl f • w v
def Good (T : Pre0 A) (f : GroupCrossedProduct A) (ψ : T.KK →+* T.KK) : Prop :=
  (∀ s : Qb p, ψ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK (gl f s)) ∧
  ∀ (V V' : Subgroup X.F) (w1 w2 w1' w2' : X.F → ℂ_[p]) (g1 g2 g1' g2' : T.KK), IsOpen (V : Set X.F) →
    w1 ∈ WeightOneHoms₄ A V → w2 ∈ WeightOneHoms₄ A V → Trn f V V' w1 w1' → Trn f V V' w2 w2' → T.IsDifferentialFormOf₂ V w1 g1 → T.IsDifferentialFormOf₂ V w2 g2 →
    T.IsDifferentialFormOf₂ V' w1' g1' → T.IsDifferentialFormOf₂ V' w2' g2' → ψ (g1 / g2) = g1' / g2'
def Mx (T : Pre0 A) (V : Subgroup X.F) : Prop :=
  ∀ s ∈ V, ∀ ψ : T.KK →+* T.KK, Good T (CrossedProductTowers.GroupCrossedProduct.inl s) ψ → s ∈ T.D
def Fix (T : Pre0 A) (O : Place (Qb p) T.KK) (e : T.E) : Prop := ∀ a, a ∈ O.1 ↔ T.act e a ∈ O.1
def Sect (T : Pre0 A) (O : Place (Qb p) T.KK) {M : AbsoluteGrothendieck.L0.Mod X} (z : Pt M) (a : Fin (M.d + 1) → ℂ_[p]) : Prop :=
  ∃ H : Subgroup (padicInertiaSubgroup p), H.FiniteIndex ∧ ∀ u ∈ H, ∃ e : T.E, (e : GroupCrossedProduct A).left ∈ M.V ∧
    gl (e : GroupCrossedProduct A) = (u : padicAbsGaloisGroup p) ∧ Fix T O e ∧
    ∀ j, form (z.c j) (M.ab (e : GroupCrossedProduct A).left) = a j - chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • a j
def Base (A : Arith X) (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) (M : AbsoluteGrothendieck.L0.Mod X) (z : Pt M) : Prop :=
  IsCuspGeneratorAtLevel M c t y U ∧ (L0.Pt.Alg z) A ∧ (∀ f ∈ U, f * y * f⁻¹ ∈ M.V ∧ M.ab (f * y * f⁻¹) = 0) ∧
  (∀ w ∈ WeightOneHoms₄ A U, w y = 0 → ∀ v ∈ M.V, M.ab v = 0 → w v = 0) ∧
  (∃ α H, CuspCocycleIsCoboundary z y α H ∧ z.m (lin z α) = 1) ∧
  ∀ x, z.Cl x → z.eta x = 0 → ∃ f ∈ U, ∃ α H, CuspCocycleIsCoboundary z (f * y * f⁻¹) α H ∧ z.m (lin z α) = 1 ∧ Eqv z.β (lin z α) x
end
variable (p)

structure In : Prop where
  h : TowerFormsPoints.In p
  emb : L0.EmbeddingStatement p
  eig : EigenvectorStatement p
  bc : BaseChangeStatement p
  dual : ClassDuality p
  pair : TransportsAndPairsExist p
  cof : CofinalityStatement p
  ce : ConstantClassPlane.ConstantClassDimensionBound p
  vis : W80.EveryPointVisible p
  r4 : W80.EigensectionValueClusterLimit p
  same : W80.CurveUniqueness p
  mult : W80.CoverMultiplicityFullLattice p
  pointProperty : W80.EigensectionValuesAtZero p
  step0 : W80.StepZeroStatement p
  dec : W77.WeightZeroOneDecomposition p
  cusp : W77.CuspCondition p
  pow : PadicPowers p
  cen : CentraliserProperties p
  span : TowerFormsPoints.AlgebraicFormsSpan p
  finL : TowerFormsPoints.FiniteSetInFiniteExtension p
  tw : TowerFormsPoints.TwistedConjugationAction p
  gens : GeneratorsOpenStabiliser p
  perf : PerfectnessStatement p
  lim : TowerFormsPoints.LimitProperties
  c3 : TowerFormsPoints.HyperplanePointGivesBlock p
  c3y : L1.HyperplaneClassEigensectionValues p
  c7p : L1.CuspClassesMultiplicityOne p
  ff : ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M],
    TowerFormsPoints.HyperplanePointsTendToPlace (Qb p) M ∧ TowerFormsPoints.OrbitCountBound (Qb p) M ∧ TowerFormsPoints.ConstantClassDimensionBound (Qb p) M

end
end AbsoluteGrothendieck.CrossedProductExtension.W82

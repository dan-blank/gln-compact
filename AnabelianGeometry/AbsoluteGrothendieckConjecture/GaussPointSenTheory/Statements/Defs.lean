import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Statement.Defs

namespace AbsoluteGrothendieck.GaussPointSenTheory.Stmt

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  MvPowerSeries Filter Topology

noncomputable section

section Input

variable (p : ℕ) [Fact p.Prime]

def isHodgeTateDatum (d e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) : Prop :=
  (∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p (d + 1 + e)), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1) ∧
  (∀ a, Continuous fun σ : padicInertiaSubgroup p => act σ a) ∧
  (∀ j, Continuous (c j)) ∧ (∀ l, Continuous (up l)) ∧
  (∀ a, (∀ j, c j a = 0) → a = 0) ∧
  (∀ σ j a, c j (act σ a) = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • c j a) ∧
  (∀ σ l a, up l (act σ a) = σ • up l a) ∧
  ∀ (lc : Fin (d + 1) → ℂ_[p]) (lu : Fin e → ℂ_[p]),
    (∀ a, ∑ j, lc j * c j a + ∑ l, lu l * up l a = 0) → lc = 0 ∧ lu = 0

end Input

section Ah

variable (p : ℕ) [Fact p.Prime]

abbrev padicComplexPowerSeries (h : ℕ) : Type := MvPowerSeries (Fin h) ℂ_[p]

def logOneAddX₂ {h : ℕ} (i : Fin h) : padicComplexPowerSeries p h := fun I =>
  if I = Finsupp.single i (I i) ∧ 0 < I i then (-1 : ℂ_[p]) ^ (I i + 1) / (I i : ℂ_[p]) else 0

def isLogHodgeTateDecomposition (d e : ℕ) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e))
    (u : Fin e → padicComplexPowerSeries p (d + 1 + e)) : Prop :=
  ∀ i : Fin (d + 1 + e), logOneAddX₂ p i =
    ∑ j, C (c j (Pi.single i 1)) * th j + ∑ l, C (up l (Pi.single i 1)) * u l

def senDerivation₂ (d e : ℕ) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (f : padicComplexPowerSeries p (d + 1 + e)) :
    padicComplexPowerSeries p (d + 1 + e) :=
  ∑ i, (1 + X i) * (∑ j, C (c j (Pi.single i 1)) * th j) * pderiv (R := ℂ_[p]) i f

def cocycleOverPadicComplex {h R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p) :
    Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h) :=
  (U σ).map (MvPowerSeries.map (rankOneBaseCp p).ι)

end Ah

structure completeAlgClosedFieldWithAction (p : ℕ) [Fact p.Prime] where
  Cp : Type
  instNF : NontriviallyNormedField Cp
  instUltrametric : IsUltrametricDist Cp
  instCS : CompleteSpace Cp
  instAlgClosed₂ : IsAlgClosed Cp
  charZeroInstance : CharZero Cp
  G : Type
  instGr : Group G
  instTopologicalSpace₂ : TopologicalSpace G
  instIsTopologicalGroup₂ : IsTopologicalGroup G
  instMulSemiringAction₂ : MulSemiringAction G Cp

attribute [instance] completeAlgClosedFieldWithAction.instNF completeAlgClosedFieldWithAction.instUltrametric completeAlgClosedFieldWithAction.instCS completeAlgClosedFieldWithAction.instAlgClosed₂
  completeAlgClosedFieldWithAction.charZeroInstance completeAlgClosedFieldWithAction.instGr completeAlgClosedFieldWithAction.instTopologicalSpace₂ completeAlgClosedFieldWithAction.instIsTopologicalGroup₂ completeAlgClosedFieldWithAction.instMulSemiringAction₂

section Over

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

structure baseLyingOverHodgeTateDatum (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (S : W4Base p Cp G) where
  io : ℂ_[p] →+* Cp
  io_norm : ∀ x, ‖io x‖ = ‖x‖
  memIffMemRangeEmbedding : ∀ y : Cp, y ∈ S.C ↔ ∃ x, io x = y
  res : G →* padicInertiaSubgroup p
  res_cont : Continuous res
  res_onto : Function.Surjective res
  io_equiv : ∀ (σ : G) (x : ℂ_[p]), σ • io x = io (res σ • x)
  chi_eq : ∀ σ, S.chi σ = inertiaCyclotomicChar p (res σ)
  ι_eq : ∀ a, S.ι a = io ((rankOneBaseCp p).ι a)
  hd : S.d = d
  he : S.e = e
  hh : S.h = d + 1 + e
  act_eq : ∀ σ a, S.act σ (a ∘ Fin.cast hh) = act (res σ) a ∘ Fin.cast hh
  c_eq : ∀ j a, S.c (Fin.cast (congrArg (· + 1) hd).symm j) (a ∘ Fin.cast hh) = io (c j a)
  up_eq : ∀ l a, S.up (Fin.cast he.symm l) (a ∘ Fin.cast hh) = io (up l a)
  smul_parameter_eq : ∀ (σ : G) j, σ • S.ta j = S.ta j
  De_of : ∀ σ : G, (∀ x ∈ S.C, σ • x = x) → σ ∈ S.De

def LeafDerivationBound (S : W4Base p Cp G) (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ) : Prop :=
  ∀ n, L.n0 ≤ n → ∀ x ∈ S.A n ⊤, S.snorm (Y.dA n x) ≤ C0 * S.snorm x

def scholzeWeinsteinLeafExists (S : W4Base p Cp G) : Prop :=
  ∃ (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ), LeafDerivationBound S L Y C0

variable {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {S : W4Base p Cp G} {L : LeafData S}

end Over

end

end AbsoluteGrothendieck.GaussPointSenTheory.Stmt

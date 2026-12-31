import AnabelianGeometry.ProPGrothendieckConjecture.GenusZeroStatement
import AnabelianGeometry.ProPGrothendieckConjecture.OpenSubgroupStatement

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField PowerSeries LaurentSeries
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {n : ℕ} (x : Fin n → Q)
def IsPadicPower₅ (y : Q) (u : ℤ_[p]) (w : Q) : Prop := ∃ e : Multiplicative ℤ_[p] →* Q, Continuous e ∧ e (.ofAdd 1) = y ∧ e (.ofAdd u) = w
def ConjugatesMarksToPowers (c : Q → Q) (la : ℤ_[p]) (u : Fin n → Q) : Prop := ∀ i, IsPadicPower₅ p (x i) la ((u i)⁻¹ * c (x i) * u i)
def PreservesMarks (c : MulAut Q) (la : ℤ_[p]) : Prop := Continuous c ∧ ∃ u, ConjugatesMarksToPowers p x c la u
def IsMarkDifferenceCharacter (j k : Fin n) (l : Q →* Multiplicative ℤ_[p]) : Prop := Continuous l ∧ ∀ m, (l (x m)).toAdd = (if m = j then 1 else 0) - if m = k then 1 else 0
def MarkIndicesDistinct (i i' j k : Fin n) : Prop := i ≠ j ∧ i ≠ k ∧ i' ≠ j ∧ i' ≠ k
def ka (i i' j k : Fin n) (c : Q → Q) : ℤ_[p] := Classical.epsilon fun t => ∃ la u l, ConjugatesMarksToPowers p x c la u ∧ IsMarkDifferenceCharacter p x j k l ∧ t = (l (u i)).toAdd - (l (u i')).toAdd
def cr {R : Type} [Field R] (a : Fin n → R) (i i' j k : Fin n) : R := (a i' - a j) * (a i - a k) / ((a i' - a k) * (a i - a j))
def DifferByInner (c d : Q → Q) : Prop := ∃ q, ∀ y, d y = q * c y * q⁻¹
def IsCompatiblePrimitiveRootSystem₄ {κ : Type} [Field κ] (ζ : ℕ → κ) : Prop := ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m
def Km {κ : Type} [Field κ] (ζ : ℕ → κ) (t : ℤ_[p]) (σ : κ → κ) (r : ℕ → κ) : Prop := ∀ m, σ (r m) = ζ m ^ (PadicInt.toZModPow m t).val * r m
variable (k κ : Type) [Field k] [Field κ] [Algebra k κ]
structure MarkedOuterAction where
  E : Type
  [g : Group E]
  [t : TopologicalSpace E]
  [tg : IsTopologicalGroup E]
  [c : CompactSpace E]
  π : E →* (κ ≃ₐ[k] κ)
  ρ : E →* MulAut Q
  πc : Continuous π
  πs : Function.Surjective π
  ρc : Continuous fun z : E × Q => ρ z.1 z.2
  st : ∀ e, PreservesMarks p x (ρ e) (ck p (π e))
  inn : ∀ e, π e = 1 → DifferByInner id (ρ e)
attribute [instance] MarkedOuterAction.g MarkedOuterAction.t MarkedOuterAction.tg MarkedOuterAction.c
variable {k κ}
structure MarkedPuncturedLine (ζ : ℕ → κ) (a : Fin n → k) where
  Ω : Type
  [f : Field Ω]
  [al : Algebra k Ω]
  [cl : IsAlgClosed Ω]
  M : IntermediateField k Ω
  [ag : Algebra.IsAlgebraic M Ω]
  z : M
  θ : κ →ₐ[k] Ω
  h : Ge M →* Q
  ep : IsCompatiblePrimitiveRootSystem₄ p ζ
  inj : Function.Injective a
  gen : k⟮z.1⟯ = M
  tr : Transcendental k z
  hc : Continuous h
  hs : Function.Surjective h
  hk : h.ker = MaxProPUnramifiedKernel M {W | ∃ i, W.valuation (z - algebraMap k M (a i)) < 1} p
  can : ∀ i, ∃ (V : ValuationSubring Ω) (s : Ge M), IsPlaceTrivialOnConstants k V ∧ V.valuation (z - algebraMap k Ω (a i)) < 1 ∧ (∀ y ∈ V, V.valuation (s.1 y - y) < 1) ∧ h s = x i ∧
    ∀ m r, r ^ p ^ m = z - algebraMap k Ω (a i) → s.1 r = θ (ζ m) * r
attribute [instance] MarkedPuncturedLine.f MarkedPuncturedLine.al MarkedPuncturedLine.cl MarkedPuncturedLine.ag
variable {p x} in
def MarkedPuncturedLine.IsGaloisActionOnMarkedLine {ζ : ℕ → κ} {a : Fin n → k} (T : MarkedPuncturedLine p x ζ a) (σ : κ ≃ₐ[k] κ) (c : Q → Q) : Prop :=
  ∃ s : T.Ω ≃ₐ[T.M] T.Ω, (∀ y, T.θ (σ y) = s (T.θ y)) ∧ ∀ u v : Ge T.M, v.1 = s * u.1 * s⁻¹ → T.h v = c (T.h u)
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω}
def StabilizesPlaceInducing (V : ValuationSubring Ω) (s : Ω ≃ₐ[F] Ω) (σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω) : Prop := (∀ y, s y ∈ V ↔ y ∈ V) ∧ ∀ y, (σ y : Ω) = s y
variable {p x} in
def FibreIsMarkedLine (A : MarkedOuterAction p x F Ω) (V : ValuationSubring Ω) {ζ : ℕ → algebraicClosure K Ω} {b : Fin n → K} (T : MarkedPuncturedLine p x ζ b) : Prop := ∀ e σ d, StabilizesPlaceInducing V (A.π e) σ → T.IsGaloisActionOnMarkedLine σ d → DifferByInner (A.ρ e) d
def IsUnramifiedOutside₃ (D : Set (ValuationSubring F)) (c : (Ω ≃ₐ[F] Ω) → ℤ_[p]) : Prop :=
  ∀ U, IsPlaceTrivialOnConstants K U → U.comap (algebraMap F Ω) ∉ D → ∀ s : Ω ≃ₐ[F] Ω, (∀ y ∈ U, U.valuation (s y - y) < 1) → c s = 0
def IsCyclotomicCocycle (c : (Ω ≃ₐ[F] Ω) → ℤ_[p]) : Prop := Continuous c ∧ ∀ s t, c (s * t) = c s + ck p s * c t
variable (O : ValuationSubring K)
def io : O⟦X⟧ →+* K⸨X⸩ := (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.map O.subtype)
def IsOpenDiscChart (ε : F →ₐ[K] K⸨X⸩) : Prop := (∃ t, ε t = io O X) ∧ ∀ f, ∃ a b, b ≠ 0 ∧ ε f * io O b = io O a
def DiscMissesPlaces (ε : F →ₐ[K] K⸨X⸩) (D : Set (ValuationSubring F)) : Prop := ∀ U, IsPlaceTrivialOnConstants K U → U.comap (algebraMap F Ω) ∈ D → ∃ (f : F) (a : _), ε f = io O a ∧ f.1 ∉ U
def IsUnitRootSystemOnDisc (ε : F →ₐ[K] K⸨X⸩) (r : ℕ → Ω) (u : O⟦X⟧) : Prop := constantCoeff u = 1 ∧ ∀ m, ∃ (f : F) (c : K) (v : O⟦X⟧), r m ^ p ^ m = f ∧ c ≠ 0 ∧ constantCoeff v = 1 ∧
  ε f = algebraMap K _ c * io O (u * v ^ p ^ m)
end
def ForallMarkedGroups (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (n : ℕ), (Fin n → Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (n : ℕ) (x : Fin n → Q),
    IsProPPuncturedSphereGroup p x → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → T p Q n x
def ForallFieldsWithAlgClosure (T : ∀ (k κ : Type) [Field k] [Field κ] [Algebra k κ], Prop) : Prop := ∀ (k κ : Type) [Field k] [CharZero k] [Field κ] [Algebra k κ] [IsAlgClosure k κ], T k κ
def ForallCurvesOverPadicFields (p : ℕ) [Fact p.Prime] (T : ∀ (K Ω : Type) [NormedField K] [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω), Set (ValuationSubring F) → ValuationSubring K → Prop) : Prop :=
  ∀ (K Ω : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) D (O : ValuationSubring K),
    Cv F D → (∀ c, c ∈ O ↔ ‖c‖ ≤ 1) → T K Ω F D O
def RationalPointsTendTo {K Ω : Type} [NormedField K] [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω) (D : Set (ValuationSubring F)) (V : ℕ → ValuationSubring Ω) (W : ValuationSubring Ω) : Prop :=
  (∀ m, LiesOverRationalPointOutside F D (V m)) ∧ LiesOverRationalPointOutside F D W ∧ Function.Injective (fun m => (V m).comap (algebraMap F Ω)) ∧
    ∀ f ∈ F, W.valuation f < 1 → ∀ ε > 0, ∀ᶠ m in Filter.atTop, ∃ c : K, ‖c‖ < ε ∧ (V m).valuation (f - algebraMap K Ω c) < 1
def G1 : Prop := ForallMarkedGroups fun p _ Q _ _ _ _ x => (∀ (y : Q) u, ∃! w, IsPadicPower₅ p y u w) ∧ (∀ j k, ∃! l, IsMarkDifferenceCharacter p x j k l) ∧ (∀ c a b, PreservesMarks p x c a → PreservesMarks p x c b → a = b) ∧
  (∀ c d a b, PreservesMarks p x c a → PreservesMarks p x d b → PreservesMarks p x (c * d) (a * b) ∧ ∃ a', a * a' = 1 ∧ PreservesMarks p x c⁻¹ a') ∧ (∀ q, PreservesMarks p x (MulAut.conj q) 1) ∧ ∀ i i' j k, MarkIndicesDistinct i i' j k →
    (∀ (c : MulAut Q) la u l, ConjugatesMarksToPowers p x c la u → IsMarkDifferenceCharacter p x j k l → ka p x i i' j k c = (l (u i)).toAdd - (l (u i')).toAdd) ∧
    (∀ c d a b, PreservesMarks p x c a → PreservesMarks p x d b → ka p x i i' j k (c * d :) = ka p x i i' j k c + a * ka p x i i' j k d) ∧
    ∀ (T : Type) [TopologicalSpace T] (c : T → MulAut Q), (∀ t, ∃ a, PreservesMarks p x (c t) a) → (∀ q, Continuous fun t => c t q) → Continuous fun t => ka p x i i' j k (c t)
def WeightOneConjugacyClasses : Prop := ForallMarkedGroups fun p _ Q _ _ _ _ x => ∀ (c : MulAut Q) la (y q : Q), PreservesMarks p x c la → ¬ IsOfFinOrder la → IsPadicPower₅ p y la (q⁻¹ * c y * q) →
  ((∀ j k l, IsMarkDifferenceCharacter p x j k l → l y = 1) → y = 1) ∧ ∀ i, (∀ j k l, IsMarkDifferenceCharacter p x j k l → l y = l (x i)) → IsConj y (x i)
def MarkedLineActionCharacterization : Prop := ForallMarkedGroups fun p _ _ _ _ _ n x => ForallFieldsWithAlgClosure fun k κ _ _ _ => ∀ R (a : Fin n → k), IsPuncturedLineAction p x R a ↔ ∃ (ζ : ℕ → κ) (T : MarkedPuncturedLine p x ζ a), ∀ σ c d, R σ c → T.IsGaloisActionOnMarkedLine σ d → DifferByInner c d
def MarkedLineOuterActionExists : Prop := ForallMarkedGroups fun p _ _ _ _ _ n x => ForallFieldsWithAlgClosure fun k κ _ _ _ => ∀ (ζ : ℕ → κ) (a : Fin n → k) (T : MarkedPuncturedLine p x ζ a), ∃ A : MarkedOuterAction p x k κ, ∀ σ c, T.IsGaloisActionOnMarkedLine σ c ↔ ∃ e, A.π e = σ ∧ A.ρ e = c
def KummerClassesOfCrossRatios : Prop := ForallMarkedGroups fun p _ _ _ _ _ n x => ForallFieldsWithAlgClosure fun k κ _ _ _ => ∀ (ζ : ℕ → κ) (a : Fin n → k) (T : MarkedPuncturedLine p x ζ a),
  (∀ j k' l, IsMarkDifferenceCharacter p x j k' l → ∀ r : ℕ → T.Ω, (∀ m, r m ^ p ^ m = (T.z - algebraMap k _ (a j)) / (T.z - algebraMap k _ (a k'))) → ∀ u, Km p (T.θ ∘ ζ) (l (T.h u)).toAdd u.1 r) ∧
  ∀ i i' j k', MarkIndicesDistinct i i' j k' → ∃ r : ℕ → κ, (∀ m, r m ^ p ^ m = algebraMap k κ (cr a i i' j k')) ∧ ∀ σ c, T.IsGaloisActionOnMarkedLine σ c → Km p ζ (ka p x i i' j k' c) σ r
def MarkedLineExists : Prop := ForallMarkedGroups fun p _ _ _ _ _ n x => ForallFieldsWithAlgClosure fun k κ _ _ _ => IsSubPadic p k → ∀ a : Fin n → k, Function.Injective a → ∃ ζ : ℕ → κ, Nonempty (MarkedPuncturedLine p x ζ a)
def RationalPointDecomposition : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) D (V : ValuationSubring Ω), Cv F D →
  (IsPlaceTrivialOnConstants K V → ∀ y ∈ V, ∃ c : algebraicClosure K Ω, V.valuation (y - c) < 1) ∧ (LiesOverRationalPointOutside F D V → ∀ σ, ∃ s : Ω ≃ₐ[F] Ω, StabilizesPlaceInducing V s σ) ∧
  ∀ f : F, f ≠ 0 → {W : ValuationSubring F | (∀ c, algebraMap K F c ∈ W) ∧ W.valuation f ≠ 1}.Finite
def MarkedActionAtRationalPoints : Prop := ForallMarkedGroups fun p _ _ _ _ _ n x => p ≠ 2 → ForallCurvesOverPadicFields p fun K Ω _ _ _ F D _ => ∀ (A : MarkedOuterAction p x F Ω) V V' (ζ ζ' : ℕ → algebraicClosure K Ω) (b b' : Fin n → K)
  (T : MarkedPuncturedLine p x ζ b) (T' : MarkedPuncturedLine p x ζ' b'), LiesOverRationalPointOutside F D V → LiesOverRationalPointOutside F D V' → FibreIsMarkedLine A V T → FibreIsMarkedLine A V' T' → ζ = ζ'
def PowerDivisibleElementsFinite : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K], {c : K | ∀ m, ∃ d, d ^ p ^ m = c}.Finite ∧
  (∃ O : ValuationSubring K, ∀ c, c ∈ O ↔ ‖c‖ ≤ 1) ∧ ∀ O : ValuationSubring K, (∀ c, c ∈ O ↔ ‖c‖ ≤ 1) → IsDiscreteValuationRing O ∧ IsAdicComplete (IsLocalRing.maximalIdeal O) O ∧
    (∀ s : O, ¬ IsUnit s → ∃! ev : O⟦X⟧ →ₐ[O] O, ev X = s) ∧ ∀ a : O⟦X⟧, a ≠ 0 → {ev : O⟦X⟧ →ₐ[O] O | ev a = 0}.Finite
def LL : Prop := ∀ (p : ℕ) [Fact p.Prime], ForallCurvesOverPadicFields p fun _ Ω _ _ _ _ D O => ∀ ε (ζ : ℕ → Ω) c, IsOpenDiscChart O ε → DiscMissesPlaces O ε D → IsCompatiblePrimitiveRootSystem₄ p ζ → IsCyclotomicCocycle p c → IsUnramifiedOutside₃ p D c → ∃ r u, IsUnitRootSystemOnDisc p O ε r u ∧ ∀ s, Km p ζ (c s) s r
def DifferentialFormOfClass : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ForallCurvesOverPadicFields p fun _ Ω _ _ _ F D O => ∀ ε (ζ : ℕ → Ω) c r u, IsOpenDiscChart O ε → IsCompatiblePrimitiveRootSystem₄ p ζ → IsUnramifiedOutside₃ p D c → IsUnitRootSystemOnDisc p O ε r u → (∀ s ∈ Ge F, Km p ζ (c s) s r) →
  (∃ g : F, io O (PowerSeries.derivative (R := O) u) = ε g * io O u) ∧ (u = 1 → ∀ s ∈ Ge F, c s = 0)
end ProPGrothendieck.MarkedLine

import Mathlib

noncomputable section
namespace ProPGrothendieck
section
variable {K Ω Q : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (C : Set (ValuationSubring L)) (p : ℕ) [Fact p.Prime]
variable (K) in
def IsPlaceTrivialOnConstants (V : ValuationSubring Ω) : Prop := V ≠ ⊤ ∧ ∀ x, IsAlgebraic K x → x ∈ V
def Ge : Subgroup (Ω ≃ₐ[L] Ω) := fixingSubgroup _ {x : Ω | IsAlgebraic K x}
def MaxProPUnramifiedKernel : Subgroup (Ge L) := sInf {U | U.Normal ∧ IsOpen (U : Set (Ge L)) ∧ (∃ e, U.index = p ^ e) ∧
  ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∉ C → ∀ s : Ge L, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ U}
def Cv : Prop := L.FG ∧ Algebra.trdeg K L = 1 ∧ algebraicClosure K L = ⊥ ∧ Algebra.IsAlgebraic L Ω ∧ C.Finite
def rel {G : Type} [Group G] {g : ℕ} (a b : Fin g → G) : G := (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod
variable [Group Q] [TopologicalSpace Q] {g : ℕ} (a b : Fin g → Q) (h : Ge L →* Q)
def IsProPSurfaceGroup : Prop := 2 ≤ g ∧ rel a b = 1 ∧ ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α β : Fin g → P, rel α β = 1 →
  ∃! t : Q →* P, IsLocallyConstant t ∧ t ∘ a = α ∧ t ∘ b = β
def IsStableUnramifiedProPQuotient : Prop := Continuous h ∧ Function.Surjective h ∧ MaxProPUnramifiedKernel L C p ≤ h.ker ∧ (h.ker.map (Ge L).subtype).Normal
def om (l m : Q →* Multiplicative ℤ_[p]) : ℤ_[p] := ∑ i, ((l (a i)).toAdd * (m (b i)).toAdd - (l (b i)).toAdd * (m (a i)).toAdd)
def ActsOnSecondHomologyBy₂ (s : Ω ≃ₐ[L] Ω) (u : ℤ_[p]) : Prop := ∀ c : Q → Q, (∀ x y : Ge L, y.1 = s * x.1 * s⁻¹ → h y = c (h x)) →
  ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (c ∘ a) (c ∘ b) l m = u * om p a b l m
def IsGroupOfUniqueCompleteCurve : Prop := ∃! M : IntermediateField K Ω, M ≤ L ∧ Algebra.trdeg K M = 1 ∧ ∃ i : Ge M →* Q, i.ker = MaxProPUnramifiedKernel M ∅ p ∧
  ∀ (s : Ge L) (t : Ge M), (∀ x, t.1 x = s.1 x) → i t = h s
variable (ι : algebraicClosure K Ω →+* PadicAlgCl p)
def Lc : Prop := FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K _ c)))
end
def IsSubPadic (p : ℕ) [Fact p.Prime] (K : Type) [Field K] : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Algebra ℚ_[p] F), (⊤ : IntermediateField ℚ_[p] F).FG ∧ Nonempty (K →+* F)
def ForallSurfaceQuotients (T : ∀ (p : ℕ) [Fact p.Prime] (K Ω Q : Type) [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) [Group Q]
    [TopologicalSpace Q] (g : ℕ), (Fin g → Q) → (Fin g → Q) → (Ge L →* Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω Q : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) C
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (g : ℕ) (a b : Fin g → Q) (h : Ge L →* Q),
    p ≠ 2 → Cv L C → IsProPSurfaceGroup p a b → IsStableUnramifiedProPQuotient L C p h → T p K Ω Q L g a b h
def SurfaceQuotientSubPadicCase : Prop := ForallSurfaceQuotients fun p _ K Ω _ _ _ _ L _ _ _ a b h => IsSubPadic p K →
  (∃ U : OpenSubgroup (Ω ≃ₐ[L] Ω), ∀ s ∈ U, ActsOnSecondHomologyBy₂ L p a b h s (cyclotomicCharacter Ω p s.toRingEquiv : ℤ_[p]ˣ)) → IsGroupOfUniqueCompleteCurve L p h
def SurfaceQuotientExamples : Prop := ∀ q g₀ : ℕ, q.Prime → q ≠ 2 → 2 ≤ g₀ → ¬ ForallSurfaceQuotients fun p _ K _ _ _ _ _ L _ _ g _ _ h =>
  p = q → g = g₀ → NumberField K → h.ker ≤ MaxProPUnramifiedKernel L ∅ p
end ProPGrothendieck

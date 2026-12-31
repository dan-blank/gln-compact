import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.GenericPoint
import AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.NumberFieldStatements

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative NumberField ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf ArithmeticCharacterCondition cy HasOnePlaceOver TrY)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps Gam)
open AbsoluteGrothendieck.L0 (Qb)
structure Lo (p : ℕ) [Fact p.Prime] (n : ℕ) where
  (B P E : Type)
  [i1 : Group B] [i2 : TopologicalSpace B] [i3 : Pf B] [i4 : Group P] [i5 : TopologicalSpace P] [i6 : Pf P] [i7 : Group E] [i8 : TopologicalSpace E] [i9 : Pf E]
  χ : B →* ℤ_[p]ˣ
  g : ℕ
  N : Mx χ g n P E
  dm : IsImageOfCurveGroupOver N ⊤
attribute [instance] Lo.i1 Lo.i2 Lo.i3 Lo.i4 Lo.i5 Lo.i6 Lo.i7 Lo.i8 Lo.i9
section
variable {p : ℕ} [Fact p.Prime] {g n k : ℕ} {B D E B' P E' P' E'' W : Type} [Group B] [TopologicalSpace B] [Group D] [TopologicalSpace D] [Group E] [TopologicalSpace E] [Group B'] [TopologicalSpace B']
  [Group P] [TopologicalSpace P] [Group E'] [TopologicalSpace E'] [Group P'] [TopologicalSpace P'] [Group E''] [TopologicalSpace E'']
def IsOpenSubgroupCusps (S : ProPSurfaceGroup p g n P) (V : Subgroup P) (i : Fin k → Fin n) (q : Fin k → P) (e : Fin k → ℕ) : Prop :=
  (∀ b (t : ℤ_[p]), q b * S.c (i b) (ofAdd t) * (q b)⁻¹ ∈ V ↔ (p : ℤ_[p]) ^ e b ∣ t) ∧ ∀ c x, ∃! b, i b = c ∧ ∃ v ∈ V, ∃ t, x = v * q b * S.c c t
variable (χ : B →* ℤ_[p]ˣ) (j : D →ₜ* E) (π : E →ₜ* B) (m : Fin n → Multiplicative ℤ_[p] →ₜ* D) (a : Fin n → ℤ_[p])
variable {χ} (M : Mx χ g n D E) (N : Mx χ g k P E') (s : Fin n ↪ Fin k) (f : E' →ₜ* E) (φ : P →ₜ* D)
end
def ProPSurfaceSubgroupLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P : Type) [Group P] [TopologicalSpace P] [Pf P] (S : ProPSurfaceGroup p g n P) (V : Subgroup P), 2 < 2 * g + n → 0 < n → IsOpen (V : Set P) →
  (∃ k i q e, IsOpenSubgroupCusps (k := k) S V i q e) ∧ ∀ k i q e, IsOpenSubgroupCusps (k := k) S V i q e → (∃ (h : ℕ) (T : ProPSurfaceGroup p h k V), 2 * h + k = V.index * (2 * g + n - 2) + 2 ∧
    ∀ b, ∃ (u : ℤ_[p]ˣ) (v : V), (v * T.c b (ofAdd (u : ℤ_[p])) * v⁻¹ : V) = q b * S.c (i b) (ofAdd (p ^ e b)) * (q b)⁻¹) ∧
    ∀ a : Fin n → ℤ_[p], (∀ b, (p : ℤ_[p]) ^ e b ∣ a (i b)) → ∀ x ∈ Subgroup.normalClosure (Set.range fun c => S.c c (ofAdd (a c))),
      x ∈ (Subgroup.normalClosure {v : V | ∃ b, v.1 = q b * S.c (i b) (ofAdd (a (i b))) * (q b)⁻¹}).map V.subtype
def OrbifoldExtensionLemma1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E B' P E' P' E'' : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  [Group B'] [TopologicalSpace B'] [Pf B'] [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] [Group P'] [TopologicalSpace P'] [Pf P']
  [Group E''] [TopologicalSpace E''] [Pf E''] (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (r : B' →* E) (A : AddedCusp M r P E') (U : AddedCusp M (MonoidHom.id E) P' E''), 2 < 2 * g + n →
  Continuous χ → Continuous r → (∀ x, M.π (r x) = 1 → x = 1) → (∃ x, ¬ IsOfFinOrder (χ (M.π (r x)))) → IsImageOfCurveGroupOver A.N ⊤ → ∃ α, IsAddedCuspEquivariantIso A U r ⊤ α
end ProPGrothendieck.OrbifoldSurfaceGroup

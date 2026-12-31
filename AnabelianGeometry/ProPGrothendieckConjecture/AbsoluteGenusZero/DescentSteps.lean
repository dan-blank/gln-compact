import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspSteps
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.InertiaSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] (S : CuspidalExtension.ProPSurfaceGroup p 0 r P) {k F : Type} [Field k] [Field F] [Algebra k F] {M : IntermediateField k F} (h : Ge M →* P)
def CuspidalInertiaGroups : Set (Set P) := insert {1} {H | ∃ i q, H = Set.range fun t => q * S.c i t * q⁻¹}
def InertiaImage (V : ValuationSubring F) : Set P := h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1}
variable {S} (u : Subgroup P → Cusp₂ S → k) (w : Subgroup P → F)
def wn (O : Subgroup P) (a b c : Cusp₂ S) : F := xr (algebraMap k F (u O a)) (algebraMap k F (u O b)) (algebraMap k F (u O c)) (w O)
def IsLayerCoordinate (O : Subgroup P) (x : F) (v : Cusp₂ S → k) : Prop := M ≤ k⟮x⟯ ∧ (∀ s, h s ∈ O ↔ s.1 x = x) ∧ ∀ V a, IsPlaceTrivialOnConstants k V → InertiaImage h V = Set.range a.1 → V.valuation (x - algebraMap k F (v a)) < 1
def HasKummerCharacters (ζ : ℕ → k) (O : Subgroup P) (x : F) (v : Cusp₂ S → k) : Prop := ∀ a b n y, ¬ SameCuspClass O a b → y ^ p ^ n = (x - algebraMap k F (v a)) / (x - algebraMap k F (v b)) →
  ∀ s, h s ∈ O → ζ n ^ (ps O a b (h s)).appr n • s.1 y = y
def IsLayerCoordinateSystem (ζ : ℕ → k) : Prop := At u ζ ∧ ∀ O, IsLayer₂ S O → IsLayerCoordinate h O (w O) (u O) ∧ HasKummerCharacters h ζ O (w O) (u O) ∧ ∀ a b c n, ThreeDistinctCuspClasses O a b c → wn u w (sb O a b n) a b c ^ p ^ n = wn u w O a b c
def Og (γ : RingAut F) (g : k → k) : Prop := ∀ c, γ (algebraMap k F c) = algebraMap k F (g c)
def ActsByCuspidalAut (γ : RingAut F) (κ : CuspidalAut S) : Prop := (∀ z, γ z ∈ M ↔ z ∈ M) ∧ ∀ s s' : Ge M, (∀ z, s'.1 (γ z) = γ (s.1 z)) → h s' = κ.1.1 (h s)
end
def ForAllGenusZeroCurves (T : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Field F] [Algebra (PadicAlgCl p) F] (M : IntermediateField (PadicAlgCl p) F), CuspidalExtension.ProPSurfaceGroup p 0 r P → (Ge M →* P) → Prop) : Prop :=
  ForAllGenusZeroSurfaceGroups fun p _ r P _ _ S => ∀ (F : Type) [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] (M : IntermediateField (PadicAlgCl p) F) C h, p ≠ 2 → IsHyperbolicCurveProGroup p {p} (CuspidalInertiaGroups S) M C h → T p r P F M S h
def MotiveConstantFieldExtension : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω Γ H H' : Type) [Field Ω] [IsAlgClosed Ω] [Group Γ] [TopologicalSpace Γ] [AddCommGroup H] [Module ℂ_[p] H] [AddCommGroup H'] [Module ℂ_[p] H']
  (π : Γ → Ω → Ω) (η : Γ →* Module.End ℂ_[p] H) Z (ι : Ω →+* PadicAlgCl p) (φ : H' ≃ₗ[ℂ_[p]] H), p ≠ 2 → IsCutOutOfCurves π η Z → ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra (PadicAlgCl p) Ω') (_ : IsAlgClosed Ω') (r : ℕ)
    (C : Fin r → IntermediateField (PadicAlgCl p) Ω') (ε : _) (B : _), ∀ (Γ' : Type) [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ'] (f : Γ' →* Γ) (π' : Γ' →* RingAut (PadicAlgCl p)) (η' : Γ' →* Module.End ℂ_[p] H'),
      Continuous f → (∀ z, IsOpen {γ | π' γ z = z}) → (∀ γ y, ι (π (f γ) y) = π' γ (ι y)) → (∀ γ l, φ (η' γ l) = η (f γ) (φ l)) → IsCurveMotiveRealization C (fun γ => π' γ) η' Z ε B
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {K Ω P E F : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] [Field F] [Algebra (PadicAlgCl p) F]
  (X : Mx (cy p K Ω) 0 r P E) (κ : E →* CuspidalAut X.S) (ι : Ω →+* PadicAlgCl p) (u : Subgroup P → Cusp₂ X.S → PadicAlgCl p) {M : IntermediateField (PadicAlgCl p) F} (h : Ge M →* P)
def IsCuspidalConjugationAction : Prop := (∀ e, (∀ q, X.j ((κ e).1.1 q) = e * X.j q * e⁻¹) ∧ (κ e).1.2.1 = cy p K Ω (X.π e)) ∧ ∀ O, IsLayer₂ X.S O → IsOpen {e | CuspidalAut.PreservesLayerAndCuspClasses (κ e) O}
def ExtendsGaloisImage (e : E) (g : RingAut (PadicAlgCl p)) : Prop := ∀ y, ι (X.π e y) = g (ι y)
def Gd : Prop := ∀ O a b c d (t₀ : ℤ), IsLayer₂ X.S O → ThreeDistinctCuspClasses O a b c → ThreeDistinctCuspClasses O a b d → ‖cr u O a b c d - t₀‖ < 1 → ¬ (p : ℤ) ∣ t₀ * (t₀ - 1) → ∃ k, ∀ e g, ExtendsGaloisImage X ι e g → cy p K Ω (X.π e) = 1 →
  CuspidalAut.PreservesLayerAndCuspClasses (κ e) O → CuspidalAut.PreservesLayerAndCuspClasses (κ e) (sb O a b k) → (∀ x, g (cr u (sb O a b k) a b c x) = cr u (sb O a b k) a b c x) → ∀ n, Tr u g (κ e) (sb O a b n) a b c d
def CrossRatiosInRange : Prop := ∀ O a b c d, IsLayer₂ X.S O → cr u O a b c d ∈ Set.range ι
end
end ProPGrothendieck.AbsoluteGenusZero

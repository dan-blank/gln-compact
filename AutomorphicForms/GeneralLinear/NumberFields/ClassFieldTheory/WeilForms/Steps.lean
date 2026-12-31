import AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Statement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.Steps
open NumberField Filter RamanujanSelberg Matrix
open GaussianFoundations.Motives (Qbar GalQ)
open GaussianFoundations.Ideles (primeClass atFin)
open scoped Classical
noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
open GeneralLinearForms.Cuspidal (IsCuspidalSystem Extra)
def St_ideles : Prop := ∀ (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N], Function.Injective (inc (algebraMap K N)) ∧ (∀ c, inc (.id K) c = c) ∧
  (∀ (E : Type) [Field E] [NumberField E] (f : K →+* N) (g : N →+* E) c, inc (g.comp f) c = inc g (inc f c)) ∧
  (IsGalois K N → ∀ c, (∀ σ : Gal(N/K), inc (σ : N →+* N) c = c) → ∃ c', inc (algebraMap K N) c' = c) ∧
  ∀ χ : IC N →ₜ* Circle, ∀ᶠ v : Pl K in cofinite, χ (inc (algebraMap K N) (primeClass v)) = ∏ᶠ w ∈ {w : Pl N | w.under (𝓞 K) = v}, χ (primeClass w)
def Unram {K : Type} [Field K] [NumberField K] (χ : IC K →ₜ* Circle) (v : Pl K) : Prop := ∀ x : (v.adicCompletion K)ˣ, ‖x.val‖ = 1 → χ (atFin v x) = 1
def St_hecke : Prop := (∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] (π : Γ →* Multiplicative ℝ) (B : Subgroup Γ), IsProperMap π → Function.Surjective π →
    IsClosed (B : Set Γ) → commutator Γ ≤ B → ∀ g ∉ B, ∃ χ : Γ →ₜ* Circle, χ g ≠ 1 ∧ ∀ b ∈ B, χ b = 1) ∧
  ∀ (K : Type) [Field K] [NumberField K], (∀ e : Pl K → ℂ, IsCuspidalSystem (ch e) ↔ ∃ χ, ch e =ᶠ[cofinite] heckeCharacterSystem χ) ∧ ∀ χ : IC K →ₜ* Circle, (∀ χ', heckeCharacterSystem χ =ᶠ[cofinite] heckeCharacterSystem χ' → χ = χ') ∧
    (∃ Y, Has Y (heckeCharacterSystem χ) ∧ ∀ v, Unram χ v → Y.HasIsobaricSatakeParameters v (heckeCharacterSystem χ v)) ∧ ∀ Y v a, Has Y (heckeCharacterSystem χ) → Y.HasIsobaricSatakeParameters v a → Unram χ v
structure Tied (M : Model) (F : Pre) (θ : M.Z →ₜ* F.W) : Prop where
  onto : Function.Surjective θ
  gal : ∀ z, F.gal (θ z) = M.gal z
  pos : ∀ z, F.pos (θ z) = M.Z.pos z
  char : ∀ (E : Type) [Field E] [NumberField E] (χ : IC E →ₜ* Circle) ξ, M.Tr ξ (heckeCharacterSystem χ) → ∀ u : M.H E, (χ (F.a (M.ε E) (θ u)) : ℂ) = ξ u
def St_quot : Prop := ∀ F : Pre, F.Ok → ∃ F' : Pre, F'.IsWeil
def St_rules : Prop := ∀ F : Pre, F.Ok → ∀ (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (i : N →+* Qbar),
  (∀ u ∈ F.H i, inc (algebraMap K N) (F.a (i.comp (algebraMap K N)) u) = ∏ σ : Gal(N/K), inc (σ : N →+* N) (F.a i u)) ∧
  ∀ w (σ : Gal(N/K)), F.Over i w σ → (∀ u ∈ F.H i, F.a i (w * u * w⁻¹) = inc (σ : N →+* N) (F.a i u)) ∧ (Subgroup.zpowers σ = ⊤ →
    inc (algebraMap K N) (F.a (i.comp (algebraMap K N)) w) = F.a i (w ^ Module.finrank K N) ∧
    ∀ u, F.Kills (i.comp (algebraMap K N)) u → u ∈ F.H i ∧ ∃ c, F.a i u = c / inc (σ : N →+* N) c)
section
variable {X Γ C : Type} [Group X] [Group Γ] [CommGroup C] [MulDistribMulAction Γ C] (s : X →* Γ)
def IsEquivariantHomOn (Δ : Subgroup Γ) (δ : X → C) : Prop := ∀ u, s u ∈ Δ → (∀ u', s u' ∈ Δ → δ (u * u') = δ u * δ u') ∧ ∀ x, δ (x * u * x⁻¹) = s x • δ u
def Extends (Δ : Subgroup Γ) (δ : X → C) : Prop := ∃ c : X → C, (∀ x y, c (x * y) = c x * s x • c y) ∧ (∀ u, s u ∈ Δ → c u = δ u) ∧ ∀ x, ∀ σ ∈ Δ, σ • c x = c x
end
def St_cocycle : Prop := ∀ (X Γ C : Type) [Group X] [Group Γ] [Fintype Γ] [CommGroup C] [MulDistribMulAction Γ C] (s : X →* Γ) (δ : X → C), Function.Surjective s →
  (IsEquivariantHomOn s ⊥ δ → ∀ Δ : Subgroup Γ, Δ.Normal → Extends s ⊥ fun u => δ u ^ Nat.card Δ / ∏ σ : Δ, σ.1 • δ u) ∧
  (IsEquivariantHomOn s ⊥ δ → ∀ b, Subgroup.zpowers (s b) = ⊤ → δ (b ^ Nat.card Γ) = 1 → Extends s ⊥ δ) ∧
  ∀ τ : Γ, (Subgroup.zpowers τ).Normal → (∀ c : C, ∏ σ : Subgroup.zpowers τ, σ.1 • c = 1 → ∃ c', c = c' / τ • c') → IsEquivariantHomOn s (.zpowers τ) δ → Extends s ⊥ δ → Extends s (.zpowers τ) δ
def St_level : Prop := ∀ F F' : Pre, F.Ok → F'.Ok → ∀ (N : Type) [Field N] [NumberField N] [IsGalois ℚ N] (i : N →+* Qbar), ∃ θ : F.W → F'.W,
  (∀ z, F'.act (θ z) i = F.act z i) ∧ (∀ z z', F'.Kills i ((θ (z * z'))⁻¹ * θ z * θ z')) ∧ ∀ z ∈ F.H i, F'.a i (θ z) = F.a i z
def St_limit : Prop := ∀ F F' : Pre, F.Ok → F'.IsWeil → ∃ θ : F.W →ₜ* F'.W, Function.Surjective θ ∧ IsProperMap θ ∧ F.Keeps F' θ
def Each (F : Pre) (Q : ∀ {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N], Datum K N → (N →+* Qbar) → Prop) : Prop :=
  F.IsWeil → ∀ (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (D : Datum K N) i, Q D i
def St_class : Prop := ∀ F, Each F fun {K N} _ _ _ _ _ D i => ∀ m (r : Param (F.WeilFormLGroup D i) m) (G : F.WeilFormLGroup D i), ∃ (E : Type) (_ : Field E) (_ : NumberField E) (j : E →+* Qbar), G.1.2 ∈ F.H j ∧
  ∀ w ∈ F.H j, F.a j w = F.a j G.1.2 → F.Over i w G.1.1.right ∧
    ∀ G' : F.WeilFormLGroup D i, G'.1.2 = w → (∀ k (x : D.X k) (n : ℕ), G.1.1.right ^ n • x = x → cycleEntryTrace G.1.1 k x n = cycleEntryTrace G'.1.1 k x n) → IsConj (r G) (r G')
end GeneralLinearForms.WeilForms

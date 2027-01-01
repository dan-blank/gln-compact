import GaussianModel.MaassForms.Curve.IsomorphicFrames
import GaussianModel.MaassForms.RichFields.ExactIsomorphism
import GaussianModel.MaassForms.RichFields.UltraproductSubfields

namespace Maass.Reduction
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Pointwise
noncomputable section

variable {F k : Lin} [Tensor F] [Tensor k] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι : Type}

def Onto (ρ : Point F k) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (Y : k.Sub ι), ∃ X, ρ X = Y

structure Conjugate (σ : SitedFieldEmbedding F F) (τ : P → P) (q : ℝ) (T T' : Frame F G P) : Prop where
  width : T'.width = q * T.width
  unit : T'.unit = T.unit / q
  sites : T'.sites = T.sites
  K_about (ψ : Profile G) (x) : T'.K ((q • ψ).about (τ x)) = σ (T.K (ψ.about x))

structure Scaling (C : Curve F G P) (q : ℝ) where
  σ : SitedFieldEmbedding F F
  surjective : σ.Surjective
  τ : P ≃ P
  τ_smul (g : G) (x) : τ (g • x) = g • τ x
  up {T} : T ∈ C.frames → ∃ T' ∈ C.frames, Conjugate σ τ q T T'
  down {T'} : T' ∈ C.frames → ∃ T ∈ C.frames, Conjugate σ τ q T T'

def Induces (ρ : Point F k) (σ : SitedFieldEmbedding F F) (σ' : SitedFieldEmbedding k k) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (X : F.Sub ι), ρ (σ X) = σ' (ρ X)

def Separated (ρ : Point F k) (𝓕 : Set (Frame F G P)) (R : Set (P × P)) : Prop :=
  ∃ s : Finset (Frame F G P × Profile G), (∀ t ∈ s, t.1 ∈ 𝓕) ∧
    ∃ δ > 0, ∀ p ∈ R, ∃ t ∈ s, δ ≤ dist (ρ (t.1.K (t.2.about p.1))) (ρ (t.1.K (t.2.about p.2)))

def StayApart (ρ : Point F k) (𝓕 : Set (Frame F G P)) : Prop := ∀ V ∈ 𝓝 (1 : G), Separated ρ 𝓕 {p | ∃ u ∉ V, u • p.1 = p.2}

structure Good (ρ : Point F k) (C : Curve F G P) : Prop where
  onto : Onto ρ
  full : C.IsFull
  scaling : ∃ q > 1, ∃ (s : Scaling C q) (σ' : SitedFieldEmbedding k k), Induces ρ s.σ σ'
  apart : StayApart ρ C.frames

def IsCluster (R : Set (P × P)) (ψ : ι → Profile G) (x : ι → P) : Prop :=
  Pairwise fun a b => ∀ u u', 0 < ψ a u → 0 < ψ b u' → (u • x a, u' • x b) ∈ R

def cut [Finite ι] (ρ : Point F k) (T : Frame F G P) (X : F.Sub Unit) (ψ : ι → Profile G) (x : ι → P) : k.Sub Unit :=
  ρ X ⊓ inter fun a => ρ (X ⊓ T.K ((ψ a).about (x a)))

def Interpolates [Fintype ι] (ρ : Point F k) (T : Frame F G P) (δ : ℝ) (ψ : ι → Profile G) (x : ι → P) : Prop :=
  rk (cut ρ T (T.K 0) ψ x) ≤ T.unit * (max (T.width - ∑ a, (ψ a).mass) 0 + δ)

structure Shape (γ : Profile G) where
  Cell : Type
  Piece : Type
  [cells : Fintype Cell]
  [pieces : Fintype Piece]
  share : Piece → ℝ
  zeros : Piece → Cell → Profile G
  profile : Cell → Profile G
  share_nonneg (j) : 0 ≤ share j
  profile_le (a) : ∃ φ : Piece → Profile G, (∀ j, Margin γ (φ j) (zeros j a)) ∧ profile a ≤ ∑ j, share j • φ j

attribute [instance] Shape.cells Shape.pieces

structure Faithful (ρ : Point F k) (C : Curve F G P) (T : Frame F G P) : Prop where
  mem : T ∈ C.frames
  interpolates {ι : Type} [Fintype ι] (ψ : ι → Profile G) (x : ι → P) {R} {δ : ℝ} : Separated ρ C.frames R → 0 < δ →
    ∀ᶠ g : ι → G in .pi fun _ => cocompact G, IsCluster R ψ (g • x) → Interpolates ρ T δ ψ (g • x)

def HasLimits {𝒰 : Ultrafilter ℕ} (C : Curve F G P) (C' : Curve (FieldUltrapower 𝒰 F) G P) : Prop :=
  ∀ (T : ℕ → Frame F G P) (w : ℝ), 0 < w → (∀ n, T n ∈ C.frames ∧ (T n).width = w ∧ (T n).K 0 = ⊤) →
    ∃ T' ∈ C'.frames, T'.width = w ∧ ∀ E, T'.K E = ulim 𝒰 fun n => (T n).K E

variable (G) in
def IsFar (𝒰 : Ultrafilter ℕ) (x : ℕ → P) : Prop := ∃ (y : P) (g : ℕ → G), Tendsto g 𝒰 (cocompact G) ∧ ∀ᶠ n in 𝒰, x n = g n • y

structure Reduced (ρ : Point F k) (C : Curve F G P) (𝒰 : Ultrafilter ℕ) where
  Q : Type
  [action : MulAction G Q]
  [points : Points G Q]
  [free : IsCancelSMul G Q]
  curve : Curve (FieldUltrapower 𝒰 k) G Q
  pt : (ℕ → P) → Q
  frame : Frame F G P → Frame (FieldUltrapower 𝒰 k) G Q
  le_atTop : ↑𝒰 ≤ (atTop : Filter ℕ)
  bound_eq : curve.bound = C.bound
  nhd_eq : curve.nhd = C.nhd
  exists_far (y) : ∃ x, IsFar G 𝒰 x ∧ pt x = y
  pt_smul (g : G) {x} : IsFar G 𝒰 x → pt (fun n => g • x n) = g • pt x
  pt_eq_iff {x y} : IsFar G 𝒰 x → IsFar G 𝒰 y → (pt x = pt y ↔ ∀ T ∈ C.frames, ∀ ψ : Profile G,
    (ulim 𝒰 fun n => ρ (T.K (ψ.about (x n)))) = ulim 𝒰 fun n => ρ (T.K (ψ.about (y n))))
  exists_faithful : ∀ w > 0, ∃ T, Faithful ρ C T ∧ T.width = w
  mem {T} : Faithful ρ C T → frame T ∈ curve.frames
  width_eq {T} : Faithful ρ C T → (frame T).width = T.width
  unit_eq {T} : Faithful ρ C T → (frame T).unit = T.unit
  sites_eq {T} : Faithful ρ C T → (frame T).sites = T.sites
  K_sum {T} {ι : Type} [Fintype ι] (ψ : ι → Profile G) {x : ι → ℕ → P} : Faithful ρ C T → (∀ a, IsFar G 𝒰 (x a)) →
    (frame T).K (∑ a, (ψ a).about (pt (x a))) = ulim 𝒰 fun n => ρ (T.K (∑ a, (ψ a).about (x a n)))

attribute [instance] Reduced.action Reduced.points Reduced.free

structure Hecke (C : Curve F G P) (p : ℕ) where
  nb : P → Fin (p + 1) → P
  neighbourSmul (g : G) (x i) : nb (g • x) i = g • nb x i
  symm (x y) : Nat.card {i // nb x i = y} = Nat.card {i // nb y i = x}
  exists_diagonal {T T'} (ψ : Profile G) : T ∈ C.frames → T' ∈ C.frames → Disjoint T.sites T'.sites → 0 < T.width → 0 < T'.width →
    ∃ D, exc (T.K 0 ⊓ T'.K 0) D ≤ T.unit * T'.unit * (p + 1) * (ψ.mass * (T.width + T'.width) + C.bound * ∫ g, ψ g ^ 2) ∧
      ∀ A B : Divisor G P, (∀ y x, 0 < A y → 0 < B x → A y + B x ≤ ∑ i, ψ.about (nb x i) y) → D ≤ T.box T' A B

end
end Maass.Reduction

import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.UnitMatrices
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.Density
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.ScalarJets
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.BaseModels
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.SitePlacement

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near FormsAsCovers.Near.Diagonal Model Model.Over
open Grand.Limit (Divisors)
open OpHom (ofFEmb)

local notation "I" => ℕ × ℕ × ℕ

variable {L : Lin} [World L] [Arith L] {F : CoverField L} {𝓣 : F.Two} {G : Set (Op F.lin)} {P P' : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [Divisors P'] {W : Counted P}
  (H : Marked F W) (B : Diagonal.Base 𝓣 G) {ψ : W.E} {u : ℕ → Op F.Sq}

structure HasMatrices (A : W.Atlas) (ψ : W.E) (u : ℕ → Op F.Sq) : Prop where
  isUnit (i : ℕ) : IsUnit (u i)
  fixes (i : ℕ) : Fixes B (u i)
  tendsto (n : ℕ) : ψ ∈ (A.piece n).V → ∀ Y : A.model.Over, Tendsto (fun i => Y.embed (Y.change.hom (H.hom (u i)))) late (Y.nearby (W.val · ψ))

theorem eventually_hasMatrices [Closed.IsCover F] (unit : ∀ i, IsUnit (u i)) (m : W.monos.Mono ψ (ofFEmb H.emb <| u ·)) : ∀ᶠ B in large 𝓣, ∀ᶠ A in W.models, HasMatrices H B.2 A ψ u := by
  filter_upwards [eventually_countable_forall.2 fun i => eventually_fixes 𝓣 (u i)] with B h
  exact (eventually_matrices m).mono fun _ k => ⟨unit, h, k⟩

namespace IsBase
variable {H B} {A : W.Atlas} {X : Model P' d'} {pull : (P → ℝ) → P' → ℝ} {f : A.model.Lower X pull} {Y : X.Over} (h : IsBase H B A) (U : ConstantCompositum (toFn H f Y))
  (Λ : (thin U.change B).Layout) {K₀ : (convex P).Convex} (low : ∀ v, poles H v ∈ Deg K₀) {M : (f.under Y).Mod K₀} {flat : Flat fun _ => M} {K : (convex P').Convex} {n : ℕ}

theorem lowMatrices (R : (h.baseComparison U Λ low).Trivial flat) (even : (h.baseComparison U Λ low).IsEven flat) (k : HasMatrices H B A ψ u) (m : ψ ∈ (A.piece n).V) :
    (h.baseComparison U Λ low).AreMatrices (n₀ := n) ⟨ψ, m⟩ (U.hom <| u ·) := fun _ p => by
  have c := Divisors.unit_mem (A.model.unit n ⟨ψ, m⟩)
  obtain ⟨i, p, mirrored, t⟩ := R.exists_diagonal (x := (U.hom <| u ·)) even h.big c (fun i => k.fixes i U.change Λ Set.subset_union_left)
    ((k.tendsto n m (f.under Y)).congr fun _ => (U.same _).symm) p
  exact ⟨i, p, (Pi.isUnit_iff.2 fun _ => (k.isUnit _).map U.hom).map mk₃, mirrored, (mem_wideSec c).2 ⟨_, (up_mk ..).symm, t⟩⟩

theorem areMatrices (dom : ∀ v, pull (poles H v) ∈ Deg K) {φ : A.model.E n} {x} (k : (h.baseComparison U Λ low).AreMatrices φ x) : (h.baseComparison₂ U Λ dom).AreMatrices (f.exp n φ) x := fun _ p =>
  (k p).imp fun _ => .imp_right fun ⟨a, b, m⟩ => let ⟨y, e, t⟩ := (mem_wideSec (Divisors.unit_mem (A.model.unit n φ))).1 m
    ⟨a, b, (mem_wideSec (Divisors.unit_mem (X.unit n _))).2 ⟨y, e, f.val n φ ▸ t.mono_right (nearby_under f Y (Divisors.unit_mem (A.model.unit n φ)))⟩⟩

end FormsAsCovers.Summit.Prime.Yoneda.IsBase

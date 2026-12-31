import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.VanishingOrder
import GaussianModel.FormsAsCovers.FibrePowers.Bands.CurveToSquare
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.OneLeg
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Integers Lin.Sub Filter Topology
open Grand (Arith thetaCode)
variable {L L₁ L₂ : Lin} [World L] [Arith L] [World L₁] [Sheaves L₁] [Places L₁] [World L₂] [Sheaves L₂] [Places L₂] {Y Z : GaussianFoundations.Flow} {M : Integers.Cover (thetaCode L) Y}
  {N : Integers.Cover (thetaCode L) Z} (S : Realisation M L₁) (R : Realisation N L₂)

theorem eventually_separable {T : Set (L₁.Sub Unit)} (h : TopologicalSpace.IsSeparable T) (alg : ∀ X ∈ T, S.curve.Alg X) (tr : ∀ u, ∀ X ∈ T, S.curve.tr u X ∈ T) :
    ∀ᶠ p : Copy L₁ L in S.ext.copies, ∀ X ∈ T, p.dom X ∧ M.field (p X) ∧ ∀ u, p (S.curve.tr u X) = M.act u (p X) := by
  have := h.separableSpace
  obtain ⟨⟨D, c, d⟩, U, c', d'⟩ := And.intro (TopologicalSpace.exists_countable_dense T) (TopologicalSpace.exists_countable_dense Y)
  filter_upwards [S.ext.eventually_forall_dom (T := T) continuous_subtype_val, (eventually_countable_ball c).2 fun X _ => (Powers.Bands.incl_back S (alg _ X.2)).and
    ((eventually_countable_ball c').2 fun u _ => S.eventually_tr (alg _ X.2) u)] with p dom k X m
  have co : Continuous fun X : T => p X.1 := (Isometry.of_dist_eq fun X Y : T => p.emb.dist_eq (dom X) (dom Y)).continuous
  have mem := d.induction (P := fun X => M.field (p X.1)) (fun X m => (k X m).1.2 ▸ M.field.incl_mem _) ((M.field.closed _).preimage co)
  refine ⟨dom ⟨X, m⟩, mem ⟨X, m⟩, d'.induction (fun u v => d.induction (P := fun X => p (S.curve.tr u X.1) = M.act u (p X.1)) (k · · |>.2 u v) (isClosed_eq ?_ ?_) ⟨X, m⟩)
    (isClosed_eq (co.comp ((S.curve.continuous_tr X).subtype_mk (tr · X m))) (M.act.continuous (mem ⟨X, m⟩)))⟩
  · exact co.comp (Isometry.of_dist_eq (f := fun X : T => (⟨_, tr u _ X.2⟩ : T)) fun X Y => (S.curve.tr u).dist_eq (alg _ X.2) (alg _ Y.2)).continuous
  · exact (Isometry.of_dist_eq fun X Y => ((M.act u).dist_eq (mem X) (mem Y)).trans (p.emb.dist_eq (dom X) (dom Y))).continuous

end FormsAsCovers.Summit.Prime

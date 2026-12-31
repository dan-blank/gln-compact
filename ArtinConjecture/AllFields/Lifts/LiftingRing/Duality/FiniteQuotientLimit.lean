import ArtinConjecture.AllFields.Selmer.Obstruction.Main
import ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.Cohomology
import ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
open scoped Classical
namespace ArtinAllFields.GaloisLifts.LiftingRing.DegreeTwoDuality
open ArtinSoluble ArtinSoluble.CA Gal DiscreteCohomology Dual AppS IsLocalRing Function Filter Topology
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A N T : Type} [CommRing A] [AddCommGroup N] [Module A N]
  {π : Representation A F.G N} {H : Subgroup (𝔾 p)} {c : F.G → F.G → N} {J : Finset F.Prime} {s : A} {n : ℕ}

variable (π H c) in
def Sol (x : F.G → N) : Prop := SmoothOn H x ∧ ∀ a b : F.G, ↑a ∈ H → ↑b ∈ H → c a b = π a (x b) - x (a * b) + x a

variable (A N n) in
abbrev JacobsonPowQuotient : Type := N ⧸ (Ring.jacobson A ^ n • ⊤ : Submodule A N)

variable (A n) in
def red : N →ₗ[A] JacobsonPowQuotient A N n := Submodule.mkQ _

variable (π n) in
def qt : Representation A F.G (JacobsonPowQuotient A N n) := π.quotient _ fun _ => Submodule.smul_top_le_comap_smul_top _ _

theorem red_act (g x) : red A n (π g x) = qt π n g (red A n x) := rfl
theorem red_surj : Surjective (red A n : N →ₗ[A] _) := Submodule.mkQ_surjective _

theorem jacobsonPowQuotient_map_equivariant {m} {φ : JacobsonPowQuotient A N m →ₗ[A] JacobsonPowQuotient A N n} (e : ∀ x, φ (red A m x) = red A n x) (g) : ∀ x, φ (qt π m g x) = qt π n g (φ x) :=
  red_surj.forall.2 fun x => by rw [← red_act, e, e, red_act]

theorem Sol.map {m x} (h : Sol (qt π m) H (fun a b => s • red A m (c a b)) x) {φ : JacobsonPowQuotient A N m →ₗ[A] JacobsonPowQuotient A N n} (e : ∀ x, φ (red A m x) = red A n x) :
    Sol (qt π n) H (fun a b => s • red A n (c a b)) fun g => φ (x g) :=
  ⟨h.1.comp₂ h.1 fun a _ => φ a, fun a b ha hb => by simpa only [map_add, map_sub, map_smul, e, jacobsonPowQuotient_map_equivariant e] using congrArg φ (h.2 a b ha hb)⟩

variable [Module.Finite A N]

theorem cont_iff [TopologicalSpace T] {h : T → N} : IsCont A h ↔ ∀ n, IsLocallyConstant fun t => red A n (h t) := by
  simp only [isCont_iff_of_finite, IsLocallyConstant.iff_eventually_eq, red, Submodule.mkQ_apply, Submodule.Quotient.eq]

theorem smooth₂ (cl : IsClosed (H : Set (𝔾 p))) (h : IsCont A fun g : H.subgroupOf F.G × H.subgroupOf F.G => c g.1 g.2) :
    SmoothOn₂ H fun a b => red A n (c a b) := by
  have : CompactSpace (H.subgroupOf F.G) := isCompact_iff_compactSpace.1 (cl.preimage continuous_subtype_val).isCompact
  have unif {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {f : G → JacobsonPowQuotient A N n} (h : IsLocallyConstant f) :
      ∀ᶠ u in 𝓝 1, ∀ a ∈ Set.univ, f (a * u) = f a := isCompact_univ.eventually_forall_of_forall_eventually fun a _ =>
    (((h.comp_continuous (continuous_snd.mul continuous_fst)).comp₂ (h.comp_continuous continuous_snd) Eq) {P | P}).mem_nhds (congrArg f (mul_one a))
  have := unif (cont_iff.1 h n)
  rw [Prod.one_eq_mk, nhds_prod_eq, eventually_prod_self_iff', nhds_induced, nhds_induced] at this
  obtain ⟨V, ⟨_, ⟨W, hW, l₁⟩, l₂⟩, e⟩ := this
  obtain ⟨W, l₀, o, one⟩ := mem_nhds_iff.1 hW
  obtain ⟨U, l⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o one
  exact ⟨U, fun a b u v ha hb hu hv uU vU => e ⟨u, hu⟩ (l₂ (l₁ (l₀ (l uU)))) ⟨v, hv⟩ (l₂ (l₁ (l₀ (l vU)))) (⟨a, ha⟩, ⟨b, hb⟩) trivial⟩

variable (π c) in
def Cyc (D : Subgroup F.G) : Prop := (IsCont A fun g : D × D => c g.1 g.2) ∧ ∀ g ∈ D, ∀ h ∈ D, ∀ l ∈ D, c (g * h) l + c g h = π g (c h l) + c g (h * l)
variable (π c) in
def Bd (D : Subgroup F.G) (u : F.G → N) : Prop := (IsCont A fun g : D => u g) ∧ ∀ g ∈ D, ∀ h ∈ D, c g h = π g (u h) - u (g * h) + u g

theorem Cyc.mem (cl : IsClosed (H : Set (𝔾 p))) (h : Cyc π c (H.subgroupOf F.G)) (n) : (fun a b => red A n (c a b)) ∈ Z2 (qt π n) H :=
  ⟨smooth₂ cl h.1, fun a b l ha hb hl => congrArg (red A n) (h.2 a ha b hb l hl)⟩

variable [IsCNL A]

variable [ResFin p A]

end ArtinAllFields.GaloisLifts.LiftingRing.DegreeTwoDuality

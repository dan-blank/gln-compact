import ArtinConjecture.AllFields.Lifts.LiftingRing.LocalLifts.PadicPowers
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.AllFields.Lifts.LiftingRing.Representability
import ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.FirstOrderGroup
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.LocalLifts
open ArtinSoluble ArtinSoluble.CA Gal Topology IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {A B R T : Type} [CommRing A] [IsCNL A] [CommRing B] [CommRing R] [TopologicalSpace T]

def cd (g : El n R) : LieAlgebraIndex n → R := Sum.elim (fun a => g.y a.1 a.2) g.e
@[simp] theorem cd_map_apply (f : B → R) (g : El n B) (i) : cd (g.map f) i = f (cd g i) := by cases i <;> rfl
theorem eq_iff_elementCoord_eq {g h : El n R} : g = h ↔ ∀ i, cd g i = cd h i :=
  ⟨fun e _ => e ▸ rfl, fun e => El.ext (Matrix.ext fun i k => e (.inl (i, k))) (funext fun j => e (.inr j))⟩
theorem map_eq_iff {I : Ideal R} {g h : El n R} : g.map (Ideal.Quotient.mk I) = h.map (Ideal.Quotient.mk I) ↔ ∀ i, cd g i - cd h i ∈ I := by
  simp only [eq_iff_elementCoord_eq, cd_map_apply, Ideal.Quotient.eq]

def ResiduallyTrivialElements (t : Fin n → A) : Type := MonoidHom.mker (groupBaseChange (Ideal.Quotient.mk (maximalIdeal A)) t)

namespace ResiduallyTrivialElements
variable {t : Fin n → A}
instance instMonoid : Monoid (ResiduallyTrivialElements t) := Submonoid.toMonoid _
def el (g : ResiduallyTrivialElements t) : El n A := Subtype.val g
def to_ (f : A →+* R) : ResiduallyTrivialElements t →* TriangularMonoid (f ∘ t) := (groupBaseChange f t).comp (Submonoid.subtype _)
def red (k : ℕ) := to_ (t := t) (Ideal.Quotient.mk (maximalIdeal A ^ k))
theorem red_eq {k} {g h : ResiduallyTrivialElements t} : red k g = red k h ↔ ∀ i, cd g.el i - cd h.el i ∈ maximalIdeal A ^ k := map_eq_iff
theorem ext {g h : ResiduallyTrivialElements t} (e : ∀ k, red k g = red k h) : g = h := Subtype.ext <| (eq_iff_elementCoord_eq (g := g.el) (h := h.el)).2 fun i => sub_eq_zero.1 <|
  (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal A).ne_top).le (Ideal.mem_iInf.2 fun k => red_eq.1 (e k) i)

instance instTopologicalSpace : TopologicalSpace (ResiduallyTrivialElements t) := ⨅ k, .induced (red k) ⊥
theorem continuous_iff {c : T → ResiduallyTrivialElements t} : Continuous c ↔ ∀ k, IsLocallyConstant fun x => red k (c x) :=
  continuous_iInf_rng.trans (forall_congr' fun _ => continuous_induced_rng.trans (@IsLocallyConstant.iff_continuous _ _ _ ⊥ (discreteTopology_bot _) _).symm)
instance : ContinuousMul (ResiduallyTrivialElements t) := ⟨continuous_iff.2 fun k => by
  simp only [map_mul]; exact (continuous_iff.1 continuous_fst k).mul (continuous_iff.1 continuous_snd k)⟩
instance instT2Space : T2Space (ResiduallyTrivialElements t) := ⟨fun g h n => by
  obtain ⟨k, n⟩ := not_forall.1 (mt ext n.symm)
  have := (continuous_iff.1 continuous_id k).isClopen_fiber (red k g)
  exact ⟨_, _, this.2, this.compl.2, rfl, n, disjoint_compl_right⟩⟩

end ResiduallyTrivialElements

variable [Algebra A R]
end ArtinAllFields.GaloisLifts.LiftingRing.LocalLifts

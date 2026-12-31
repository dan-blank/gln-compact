import GaussianModel.FormsAsCovers.RankModules.RationalSubmodules.InvariantFormulas
import GaussianModel.FormsAsCovers.RankModules.RationalSubmodules.LowerPartClosure
import GaussianModel.FormsAsCovers.RankModules.WildModules.Defs

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits RamanujanBound GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Filter Topology Twists
open GaussianFoundations.Galois (SitedFieldEmbedding)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {J : Type} [Fintype J] {β β' γ ζ : ℝ} {size steps : ℝ → ℕ} {r : ℕ}
  (P : Perfect D r) (W : Twists σ J β size) (M : D)

def Twists.head : W.total M ⟶ M := biproduct.π _ W.first ≫ W.unit.hom.app M

structure Acting extends P.Sections M where
  total {a b : ℝ} : sec a b → ((P.T a).obj (W.total M) ⟶ (P.T b).obj (W.total M))
  head {a b} (s : sec a b) : total s ≫ (P.T b).map (W.head M) = (P.T a).map (W.head M) ≫ s.1

variable {P W M}

namespace Acting
variable (S : Acting P W M)

def Commutes (u : W.total M ⟶ W.total M) : Prop := ∀ ⦃a b⦄ (s : S.sec a b), S.total s ≫ (P.T b).map u = (P.T a).map u ≫ S.total s

variable {S} {u v : W.total M ⟶ W.total M} in
theorem Commutes.closed (h : S.Commutes u) (k : S.Commutes v) : S.Commutes (-u) ∧ S.Commutes (u + v) ∧ S.Commutes (v ≫ u) :=
  ⟨fun _ _ s => by simp [h s], fun _ _ s => by simp [h s, k s], fun _ _ s => by simp [h s, reassoc_of% k s]⟩

theorem commutes_zero_one : S.Commutes 0 ∧ S.Commutes (𝟙 _) := by simp [Commutes]

def commutant (𝓕 : Filter (Acting P W M)) : Subring (End (W.total M)) where
  carrier := {u | ∀ᶠ S : Acting P W M in 𝓕, S.Commutes u.asHom}
  zero_mem' := by exact Eventually.of_forall fun S => (commutes_zero_one S).1
  one_mem' := by exact Eventually.of_forall fun S => (commutes_zero_one S).2
  neg_mem' := by intro u h; simp only [Set.mem_ofPred] at h ⊢; filter_upwards [h] with S h using (h.closed h).1
  add_mem' := by intro u v h k; simp only [Set.mem_ofPred] at h k ⊢; filter_upwards [h, k] with S h k using (h.closed k).2.1
  mul_mem' := by intro u v h k; simp only [Set.mem_ofPred] at h k ⊢; filter_upwards [h, k] with S h k using (h.closed k).2.2

def lifted (𝓕 : Filter (Acting P W M)) : Formulas (W.total M) where
  Mem f := ∀ᶠ S in 𝓕, ∀ ⦃a b⦄ (s : S.sec a b), ∃ v, v ≫ (P.T b).map f = (P.T a).map f ≫ S.total s
  ring := commutant 𝓕
  id := by simp
  comp h k := (h.and k).mono fun S h _ _ s => (h.1 s).imp fun v e => by simpa [reassoc_of% e] using _ ≫= h.2 s
  sum h k := (h.and k).mono fun S h a b s => by
    obtain ⟨u, e⟩ := h.1 s; obtain ⟨v, e'⟩ := h.2 s
    refine ⟨(P.T a).map biprod.fst ≫ u ≫ (P.T b).map biprod.inl + (P.T a).map biprod.snd ≫ v ≫ (P.T b).map biprod.inr, ?_⟩
    simp only [Preadditive.add_comp, Category.assoc, ← Functor.map_comp, biprod.inl_desc, biprod.inr_desc, e, e']
    simp [biprod.desc_eq]
  pull {_ _ _ _ f g u h p} x y z t o := (x.and (y.and z)).mono fun S k a b s => by
    obtain ⟨v, e⟩ := k.1 s; obtain ⟨v', e'⟩ := k.2.1 s
    obtain ⟨i, q⟩ := t.lift (p ≫ f ≫ u) (by simpa using o.zero)
    have c : S.total s ≫ (P.T b).map u = (P.T a).map u ≫ S.total s := k.2.2 s
    refine ((o.map (P.T b)).lift ((P.T a).map p ≫ v) ?_).imp fun w k => by simp [reassoc_of% k, e]
    simp only [Functor.map_comp, Category.assoc, reassoc_of% e, reassoc_of% c]
    simp only [← Functor.map_comp_assoc, ← q]
    simp [← reassoc_of% e', (t.map (P.T b)).zero]

end Acting

variable {k N : Lin} [Tensor k] [Complete k] [Products k] [Sited N] {ι I : Type} {𝒱 : Filter I} [𝒱.NeBot]

structure IsPure (Φ : LimChart (W.total M) N σ 𝒱) (K : Kron k ι) (j : SitedFieldEmbedding k N) (𝓕 : Filter (Acting P W M)) : Prop where
  fit : ∃ β steps, P.Fits σ β steps
  complete : Shear.IsComplete σ
  bdd (b) : ∃ C, ∀ E, σ.mass ((P.T b).obj E) ≤ C * σ.mass E
  last : W.T W.last = P.T 1
  regular : W.Regular M
  first_mem : ∀ᶠ S in 𝓕, S.Commutes (W.act M (𝟙 (W.T W.first)))
  sec_mem : ∀ s ∈ W.sec W.first W.last, ∀ᶠ S in 𝓕, S.Commutes (W.act M s)
  p : K.p.map j.toHom = oper Φ fun _ => 𝟙 (W.T W.first)
  q : K.q.map j.toHom = oper Φ fun _ => 𝟙 (W.T W.last)
  sec {a b} (s) : (∀ i, s i ∈ W.sec a b) → ∃ x ∈ own K.toMod, x.map j.toHom = oper Φ s
  full : ∀ x ∈ off K.ring K.spare, ∃ u : I → _, (∀ i, ∀ᶠ S in 𝓕, S.Commutes (u i)) ∧ Φ.op u = x.map j.toHom

end FormsAsCovers.Labels

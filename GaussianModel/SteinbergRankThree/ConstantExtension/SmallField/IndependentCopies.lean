import GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.UltrapowerEmbedding
import GaussianModel.SteinbergRankThree.Descent.Walls.IndependentCopies
import GaussianModel.MaassForms.RichFields.IteratedUltraproduct

namespace SteinbergRankThree.Descent.OrderedCopies
open GaussianFoundations GaussianFoundations.Galois Maass Filter

variable {k K F A A' : Lin} [Tensor k] [Complete k] [Tensor K] [Complete K] [Tensor F] [Complete F] [Tensor A] [Tensor A'] {ι I J : Type} [Finite ι] {n : ℕ}

def Views (E : SubField F) (h : SitedFieldEmbedding F A) (P Q : SubField A) : Prop :=
  ∃ (I : Type) (𝒰 : Ultrafilter I) (σ : PartialFieldEmb Q (FieldUltrapower 𝒰 F)),
    (∀ {ι : Type} [Finite ι] (X : F.Sub ι), σ (h X) = udiag 𝒰 F X) ∧ ∀ {ι : Type} [Finite ι] {X : A.Sub ι}, P X → E.upow 𝒰 (σ X)

theorem exists_ultrapower_eq_iff {e : SitedFieldEmbedding K F} {𝒰 : Ultrafilter I} {X : (FieldUltrapower 𝒰 F).Sub ι} : (∃ Y, e.upow 𝒰 Y = X) ↔ e.range.upow 𝒰 X := by
  rw [← SitedFieldEmbedding.range_apply, SitedFieldEmbedding.range_uprod]

theorem views {e : SitedFieldEmbedding K F} (C : OrderedCopies e n) {j} (l : j < n) : Views e.range (C.high j) (C.field j) (C.field (j + 1)) := by
  simpa only [exists_ultrapower_eq_iff, Views] using C.view j l

theorem exists_choices (𝒱 : Ultrafilter J) (𝒰 : Ultrafilter I) : ∃ (D : Type) (𝒲 : Ultrafilter D) (f : D → J → I),
    Tendsto (fun p : D × J => (p.2, f p.1 p.2)) (uiter 𝒲 fun _ => 𝒱) (uiter 𝒱 fun _ => 𝒰) := by
  classical
  choose pick mem using fun s : Finset (Set I) => (s.eventually_all.2 fun S _ => eventually_imp_distrib_left.2
    fun m : S ∈ 𝒰 => eventually_mem_set.2 (Ultrafilter.mem_coe.2 m)).exists
  refine ⟨J → Finset (Set I), .of atTop, fun T j => pick (T j), fun S m => eventually_uiter.2 ?_⟩
  filter_upwards [Ultrafilter.of_le atTop (eventually_ge_atTop fun j => ({{i | (j, i) ∈ S}} : Finset (Set I)))] with T l
  exact (eventually_uiter.1 m).mono fun j => mem _ _ (l j (Finset.mem_singleton_self _))

namespace Views
variable {E : SubField F} {h : SitedFieldEmbedding F A} {P Q : SubField A} (v : Views E h P Q)
include v

variable (l : P ≤ Q) (m : ∀ {ι : Type} [Finite ι] (X : F.Sub ι), Q (h X)) (𝒱 : Ultrafilter J)
include l m

theorem exists_flatten : ∃ (I : Type) (𝒰 : Ultrafilter I) (σ : PartialFieldEmb (Q.upow 𝒱) (FieldUltrapower (uiter 𝒱 fun _ => 𝒰) F)),
    (∀ {ι : Type} [Finite ι] (X : J → F.Sub ι) [HasLim X], σ (ulim 𝒱 fun j => h (X j)) = ulim _ fun p => X p.1) ∧
      ∀ {ι : Type} [Finite ι] {X : (FieldUltrapower 𝒱 A).Sub ι}, P.upow 𝒱 X → E.upow _ (σ X) := by
  obtain ⟨I, 𝒰, σ, diag, low⟩ := v
  refine ⟨I, 𝒰, (FieldUltraproduct.flatten 𝒱 (fun _ => 𝒰) fun _ _ => F).compPartialFieldEmb (σ.upow 𝒱), fun X _ => ?_, ?_⟩
  · have := HasLim.comp X (Prod.fst : J × I → J)
    simpa [m, diag] using FieldUltraproduct.flatten_ultralimit (𝒰 := 𝒱) (𝒱 := fun _ => 𝒰) fun j _ => X j
  · rintro ι _ _ ⟨X, _, x, rfl⟩
    have := HasLim.partialFieldEmb_apply (fun _ => σ) fun j => l (x j)
    refine (FieldUltraproduct.uprod_flatten (F := fun _ _ => E)).2 ?_
    change SubField.uprod 𝒱 _ (σ.upow 𝒱 _)
    rw [PartialFieldEmb.uprod_ultralimit _ fun j => l (x j)]
    exact SubField.uprod_ultralimit (.of_forall fun j => low (x j))

theorem diag : Views E ((udiag 𝒱 A).comp h) (P.upow 𝒱) (Q.upow 𝒱) :=
  have ⟨_, _, σ, high, low⟩ := v.exists_flatten l m 𝒱
  ⟨_, _, σ, fun X => by simpa using high fun _ => X, low⟩

theorem upow : Views (E.upow 𝒱) (h.upow 𝒱) (P.upow 𝒱) (Q.upow 𝒱) := by
  obtain ⟨I, 𝒰, σ, high, low⟩ := v.exists_flatten l m 𝒱
  obtain ⟨D, 𝒲, f, t⟩ := exists_choices 𝒱 𝒰
  refine ⟨D, 𝒲, ((FieldUltraproduct.iterate 𝒲 (fun _ => 𝒱) fun _ _ => F).comp (FieldUltraproduct.reindex (fun _ => F) t)).compPartialFieldEmb σ, fun X => ?_, fun x => ?_⟩
  · obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    have := HasLim.comp X (Prod.fst : J × I → J); have := HasLim.comp X (Prod.snd : D × J → J)
    simp [high]
  · obtain ⟨Y, _, y, eq⟩ := low x
    have := HasLim.comp Y fun p : D × J => (p.2, f p.1 p.2)
    refine (FieldUltraproduct.uprod_iterate (F := fun _ _ => E) (Y := FieldUltraproduct.reindex _ t (σ _))).2 ?_
    rw [← eq, FieldUltraproduct.reindex_ultralimit]; exact SubField.uprod_ultralimit (.of_forall fun _ => y _)

end Views

noncomputable def upow {e : SitedFieldEmbedding K F} (C : OrderedCopies e n) (𝒱 : Ultrafilter J) : OrderedCopies (e.upow 𝒱) n where
  A := FieldUltrapower 𝒱 C.A
  field j := (C.field j).upow 𝒱
  mono _ _ l := SubField.ultrapower_mono (C.mono l)
  rich j l := (C.rich j l).upow 𝒱
  high j := (C.high j).upow 𝒱
  low_mem j l _ _ X := by
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    simp only [SitedFieldEmbedding.uprod_ultralimit]; exact SubField.uprod_ultralimit (.of_forall fun _ => C.low_mem j l _)
  high_mem j l _ _ X := by
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    simp only [SitedFieldEmbedding.uprod_ultralimit]; exact SubField.uprod_ultralimit (.of_forall fun _ => C.high_mem j l _)
  view j l := by
    simpa only [exists_ultrapower_eq_iff, Views, SitedFieldEmbedding.range_uprod] using (C.views l).upow (C.mono j.le_succ) (C.high_mem j l) 𝒱

variable {𝒰 : Ultrafilter I} {e : SitedFieldEmbedding K (FieldUltrapower 𝒰 k)}

variable [IsRich k] {i : SitedFieldEmbedding k K} (swaps : i.range.Swaps ⊤) (const : ∀ {ι : Type} [Finite ι] (X : k.Sub ι), e (i X) = udiag 𝒰 k X)
  (comm : ∀ {ι J : Type} [Finite ι] (𝒱 : Ultrafilter J) (Y : K.Sub ι) (X),
    rk ((udiag 𝒱 k).upow 𝒰 (e Y) ⊓ udiag 𝒰 _ X) = rk (udiag 𝒱 _ (e Y) ⊓ (udiag 𝒰 k).upow 𝒱 X))
include swaps const comm

end SteinbergRankThree.Descent.OrderedCopies

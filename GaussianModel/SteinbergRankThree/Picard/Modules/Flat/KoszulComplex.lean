import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.Realisation
import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.CyclesBoundaries
import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.Defs
import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.KoszulMcCoy
import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.LinearSections
import GaussianModel.SteinbergRankThree.Picard.Modules.BranchesRoots

namespace SteinbergRankThree.Hodge

open GaussianFoundations GaussianFoundations.Galois Maass Filter Finset Picard.Modules Picard.Modules.Flat

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓕 : Family V} {h : ℕ} {κ ω : ℕ → ℝ} {s t : Ω.Map Unit Unit}

namespace Sheaf

variable (X X' : Sheaf V) {X'' : Sheaf V} {n : ℕ}

noncomputable def homs (n : ℕ) : AddSubgroup (Ω.Map Unit Unit) := (V.const.toClass.subring Unit).toAddSubgroup ⊓
  ⨅ F ∈ ([(·.source), (·.kernel), top, bot] : List (Sheaf V → _)), ⨅ x ∈ F X n, .comap (.mk' (· x) fun _ _ => rfl) (.ofClass (F X' n))

variable {X X'}

theorem mem_homs : t ∈ X.homs X' n ↔ V.const t.graph ∧ t.image (X.source n) ≤ X'.source n ∧ t.image (X.kernel n) ≤ X'.kernel n ∧
    t.image (X.top n) ≤ X'.top n ∧ t.image (X.bot n) ≤ X'.bot n := and_congr .rfl (by simp [SetLike.le_def]; rfl)

theorem Maps.mem {R t} (m : X.Maps X' R t) (n) : t n ∈ X.homs X' n := mem_homs.2 ⟨m.const n, m.source n, m.kernel n, m.top n, m.bot n⟩

variable (𝓕 κ ω X) in
structure Gives (N Z : ℕ → Ω.Sub Unit) : Prop where
  top (n : ℕ) : X.top n = N n
  out : ∃ M, X.Realised 𝓕 κ ω M ∧ ∀ n, X.source n ⊓ Z n = X.source n ⊓ (X.low n ⊔ M n)

end Sheaf

variable (V h) in
@[ext] structure Graded where
  term : ℕ → Sheaf V
  op : ℕ → ℕ → Fin h → Ω.Map Unit Unit
  sites : ℕ → Set Site
  sites_eq (a) : (term a).sites = sites
  const (n a c) : V.const (op n a c).graph
  on_op (n a c) : On (sites n) (op n a c).graph
  maps {a} (c) : a < h → (term a).Maps (term (a + 1)) sites (op · a c)
  acts (n) : Acts (op n) fun a => (term a).top n

namespace Graded

variable (X : Graded V h)

theorem countable (n) : (X.sites n).Countable := X.sites_eq 0 ▸ (X.term 0).countable n

@[simps] def mul (f : Copy V) (o : f.Off X.sites) : Graded V h where
  term a := (X.term a).mul f
  op := X.op
  sites n := X.sites n ∪ f.sites n
  sites_eq a := funext fun n => by simp [X.sites_eq]
  const := X.const
  on_op n a c := On.mono (X.on_op n a c) Set.subset_union_left
  maps c l := (X.maps c l).mul o
  acts n := ⟨fun c m => ⟨(X.acts n).mem c m.1, image_le_of_off (X.on_op n _ c) (f.on_source n) (o.disjoint n) (Lin.Map.mem_image.2 ⟨_, m.2, rfl⟩)⟩,
    fun c d m => (X.acts n).comm c d m.1⟩

variable (𝓕 κ) in
def Tempered : Prop := ∀ a ≤ h, 𝓕.Tempered κ (X.term a).source (X.term a).kernel

variable [Complete Ω] {Y Y' : ℕ → Sys Ω}

end Graded

end SteinbergRankThree.Hodge

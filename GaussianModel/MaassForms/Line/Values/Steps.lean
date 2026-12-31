import GaussianModel.MaassForms.Line.Values.Count
import GaussianModel.MaassForms.RichFields.Cancellation
import GaussianModel.MaassForms.RichFields.SubspaceComparison

noncomputable section
namespace Maass.Line
open GaussianFoundations GaussianFoundations.Galois Filter Topology Set
variable {k k' : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor k'] [Complete k'] [IsRich k'] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P]
  {C : Curve k G P} {T : Frame k G P} {M N : Problem k G P} [Finite M] [Finite N] {A B E : Divisor G P} {Y : k.Sub Unit} {D D' : ℝ} {R : Set Site} {u : P}

theorem Off.mono (h : Off B u) (l : A ≤ B) : Off A u := Eventually.mono h fun _ e => ((l _).trans e.le).antisymm (A.nonneg _)
theorem Off.add (h : Off A u) (h' : Off B u) : Off (A + B) u := by filter_upwards [h, h'] with g a b; simp [a, b]
theorem off_zero : Off (0 : Divisor G P) u := .of_forall fun _ => rfl

theorem Off.thin (h : Off A u) : ∀ᶠ β in thin G, Disjoint (β.about u) A := (thin_support h).mono fun β s => Divisor.disjoint_def.2 fun x =>
  ((β.about u).nonneg x).eq_or_lt'.imp_right fun p => by obtain ⟨g, q, rfl⟩ := Divisor.about_pos.1 p; exact s (subset_tsupport _ q.ne')

theorem off_of_disjoint (p : 0 < E u) (d : Disjoint E A) : Off A u :=
  (((E.continuous_orbit u).tendsto 1).eventually_const_lt (by simpa using p)).mono fun _ p => (Divisor.disjoint_def.1 d _).resolve_left p.ne'

theorem Unmarked.thin (h : Unmarked M u) : ∀ᶠ β in thin G, ∀ m ∈ M, Disjoint (β.about u) m.1 := (toFinite M).eventually_all.2 fun m k => (h m k).thin

theorem frequently_pos : ∃ᶠ α : Profile G in thin G, 0 < α 1 := frequently_iff.2 fun m => by
  obtain ⟨V, v, δ, d, h⟩ := eventually_thin.1 m
  obtain ⟨f, a, b, c, e⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : G))) isOpen_interior.isClosed_compl
    (disjoint_singleton_left.2 (not_not.2 (mem_interior_iff_mem_nhds.2 v)))
  have p : 0 < (δ • Divisor.ofFun f (fun g => (e g).1) f.continuous c) 1 := by simp [a rfl, d]
  exact ⟨_, h _ (fun z => by rw [z] at p; simp at p) (fun g n => interior_subset (not_not.1 fun z => by simp [b z] at n))
    fun g => by simpa [d.le, d] using (e g).2, p⟩

theorem about_self_pos {α : Profile G} (p : 0 < α 1) (u : P) : 0 < α.about u u := Divisor.about_pos.2 ⟨1, p, one_smul _ _⟩

variable (M) in
theorem eventually_unmarked : ∀ᶠ u in far G P, Unmarked M u := (toFinite M).eventually_all.2 fun m _ =>
  frequently_pos.exists.elim fun α p => (Divisor.eventually_disjoint α m.1).mono fun u => off_of_disjoint (about_self_pos p u)

end Maass.Line

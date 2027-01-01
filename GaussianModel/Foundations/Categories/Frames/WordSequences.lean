import GaussianModel.Foundations.Categories.Frames.LimitOfCharts
import GaussianModel.Foundations.Categories.Frames.Words
import GaussianModel.Foundations.Categories.Frames.StrictFactors
import GaussianModel.Foundations.Categories.StrictConstants.LimitRealisations

noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory MonoidalCategory Function Filter Topology Statement Bridge
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L L' : Lin} [World L]
  [World L'] {ξ : ℕ → ℝ} (Λ : LimitCategory (fun _ => C) ξ) (Ω : ModelUltralimit (hyperfilter ℕ) (fun _ => L) (fun n => (ξ n).exp) L')
  {U V : ConstSeq fun _ => C} {κ : Type} [Finite κ]

abbrev seq {W : ℕ → C} (s : ∀ n, Spectator (W n)) : ConstSeq fun _ => C := ⟨W, fun n => (s n).const, 1, .of_forall fun n => (s n).rank.le⟩

namespace Converges
variable {Λ Ω} {c : ∀ n, Chart L (V.obj n)} {d : Chart L' (Λ.strict.obj V)} (h : Converges Ω c d) {c' : ∀ n, Chart L (U.obj n)}
  {d' : Chart L' (Λ.strict.obj U)}
include h

theorem to_pad (p : Pad Λ.strict U V) {X} {Y : SumSubobject _ κ} (t : Λ.SumTo (F := U.tame ξ) X Y) :
    Ω.To (fun n => c n (push (p.u.hom n) (up (p.P.obj n) (X n)))) (d (p Y)) := by
  refine h (.of_dist ((((Λ.sumTo_top (F := p.P.tame ξ)).tensor t).reindex (.punitProd κ)).push (F' := V.tame ξ) ⟨p.u.hom⟩) ?_)
  have e : Functor.LaxMonoidal.μ Λ.strict p.P U = Functor.LaxMonoidal.μ Λ.lim _ _ := (congrArg (_ ≫ ·) (Λ.lim.map_id _)).trans (Category.comp_id _)
  rw [Pad.apply_eq, e, ← push_push]; exact (congrArg (dist _ <| push _ ·) ((pushHom _).map_reindex ..)).trans (dist_self _)

end Converges

variable (C) in
abbrev Words := ℕ → {l : List (Letter C) // l.Nodup}

def long : Filter (Words C) := .ofCountableInter {p | ∃ s : ℕ → List (Letter C), ∀ t : Words C, (∀ᶠ n in hyperfilter ℕ, s n ⊆ t n) → t ∈ p}
  (fun F c h => by
    obtain ⟨f, e⟩ := Set.countable_iff_exists_subset_range.1 c
    choose! s h using h
    refine ⟨fun n => (List.range n).flatMap fun i => @s (f i) n, fun t l p m => h m t ?_⟩
    obtain ⟨i, rfl⟩ := e m
    filter_upwards [l, Nat.hyperfilter_le_atTop (eventually_gt_atTop i)] with n l k a m using l (List.mem_flatMap.2 ⟨i, List.mem_range.2 k, m⟩))
  fun _ _ ⟨s, e⟩ h => ⟨s, fun t l => h (e t l)⟩

instance : CountableInterFilter (long (C := C)) := countableInter_ofCountableInter ..

variable (K : Completion C L) (t : Words C)

abbrev Words.obj := seq fun n => spectator_word (U := factor C) (·.2.2) (t n)

variable {Ω K} {Y : L'.Sub κ}

end GaussianFoundations.Cat.Frames

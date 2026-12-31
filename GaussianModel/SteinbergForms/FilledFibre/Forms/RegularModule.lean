import GaussianModel.SteinbergForms.FilledFibre.Forms.Monomials
import GaussianModel.SteinbergForms.FilledFibre.Forms.Koszul
import GaussianModel.SteinbergForms.Crossing.Depth.DeepLattice

noncomputable section
open GaussianFoundations RankTwoForms ValuedField Finset

namespace SteinbergForms.Lifting.Rep
open Filling (cech)
variable {K : Lin} [Tensor K] [ValuedField K] {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} {σ : J → Type} [∀ a, Finite (σ a)] {R : Rep K A σ}
  {V : ∀ a, K.Sub (σ a)} {X : ∀ a, K.Mod (σ a)} {n : ℕ} {a : ℕ → J} {x : Fin n → B}

theorem Lattice.homology_of_cech (h : R.Lattice V X) (c : A.IsChain a x) {G : Type*} [AddCommGroup G] (φ : ∀ I : Finset (Fin n), (σ (a #I) → (Data.lin K).M) →+ G)
    (inj : ∀ I : Finset (Fin n), ∀ z ∈ X (a #I), φ I z = 0 → z = 0)
    (comm : ∀ I : Finset (Fin n), ∀ i ∈ I, ∀ z, φ I (sub.onMap (R.act (a #(I.erase i)) (a #I) (x i)) z) = φ (I.erase i) z)
    (ex : ∀ ω : ∀ I : Finset (Fin n), σ (a #I) → _, (∀ I, ω I ∈ X (a #I)) → (cech fun I => φ I (ω I)) = 0 →
      ∃ η : ∀ I : Finset (Fin n), σ (a #I) → _, (∀ I, η I ∈ X (a #I)) ∧ (cech fun I => φ I (η I)) = fun I => φ I (ω I)) (θ) :
    (h.cut θ).mod.homology a x = 0 := by
  let d := blockMap (σ := fun I : Finset (Fin n) => σ (a #I)) (τ := fun I : Finset (Fin n) => σ (a #I)) fun I L => R.act _ _ (c.block.entry I L)
  let Λ := Lin.Sub.sigma fun I : Finset (Fin n) => X (a #I)
  have le : d.act Λ ≤ Λ := Lattice.image_le h.stable c.block
  have app (z L) : φ L (fun k => sub.onMap d z ⟨L, k⟩) = cech (fun I => φ I fun k => z ⟨I, k⟩) L := by
    let f (I : Finset (Fin n)) : A.hom (a #I) (a #L) →+ G := .mk' (fun s => φ L (sub.onMap (R.act _ _ s) fun k => z ⟨I, k⟩)) fun s t => by simp [R.act_add s.2 t.2]
    have e (I : Finset (Fin n)) : (⟨_, c.block.mem I L⟩ : A.hom (a #I) (a #L)) =
        ∑ i : L, if e : L.erase i = I then (-1 : ℤ) ^ #(L.filter (· < i.1)) • ⟨x i, e ▸ c.erase i.2⟩ else 0 :=
      Subtype.ext ((sum_congr rfl fun i _ => by split <;> rfl).trans (Submodule.coe_sum ..).symm)
    trans ∑ I, f I ⟨_, c.block.mem I L⟩
    · refine (congrArg _ (funext fun k => ?_)).trans (map_sum (φ L) ..)
      rw [onMap_blockMap, blockMap_apply, Finset.sum_apply]
    · simp only [e, map_sum]
      rw [sum_comm, cech, ← sum_coe_sort L]
      refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_eq_single (L.erase i) fun _ h => by simp [h.symm], dite_eq_left rfl, map_zsmul]; exact congrArg _ (comm L i i.2 _)
  have ker : Λ ⊓ sub d.ker ≤ d.act Λ := fun z m => by
    have zero : sub.onMap d z = 0 := by simpa using m.2
    obtain ⟨η, p, e⟩ := ex _ (Lin.Sub.mem_sigma.1 m.1) (funext fun I => by rw [← app, zero]; exact map_zero _)
    have i : (fun p => η p.1 p.2) ∈ Λ := Lin.Sub.mem_sigma.2 p
    refine (mem_act _).2 ⟨_, i, funext fun ⟨I, k⟩ => congrFun (sub_eq_zero.1 (inj I _
      (sub_mem (Lin.Sub.mem_sigma.1 (le ((mem_act _).2 ⟨_, i, rfl⟩)) I) (Lin.Sub.mem_sigma.1 m.1 I)) ?_)) k⟩
    rw [map_sub, app, sub_eq_zero]; exact congrFun e I
  have w : Λ ≲ ball 0 := (Within.sigma fun _ => h.bounded _).trans_le (sigma_ball 0).le
  have s : span Λ = .sigma fun I : Finset (Fin n) => V (a #I) := by simp only [Λ, hom_sigma, h.span_eq]
  have r : rk (span Λ) = ∑ I : Finset (Fin n), rk (V (a #I)) := by rw [s, rk_sigma]
  have p := Degrees.Mod.homology_nonneg (N := h.space.mod) c
  rw [Degrees.Mod.homology, ← Degrees.Mod.ranks_koszul _ c, Pair.ranks_mod] at p
  change 0 ≤ ∑ I : Finset (Fin n), exc (V (a #I)) ⊥ - 2 * exc (d.image (.sigma fun I : Finset (Fin n) => V (a #I))) (.sigma fun _ => ⊥) at p
  rw [← s, show Lin.Sub.sigma (fun I : Finset (Fin n) => (⊥ : K.Sub (σ (a #I)))) = ⊥ by ext; simp [funext_iff, Sigma.forall]] at p
  simp only [excess_bot₂, ← r] at p
  refine le_antisymm ?_ (Degrees.Mod.homology_nonneg _ c)
  rw [Degrees.Mod.homology, ← Degrees.Mod.ranks_koszul _ c, Lattice.ranks_eq]
  change ∑ I : Finset (Fin n), len (X (a #I)) (twist |θ| (X (a #I))) - 2 * len (d.act Λ) (.sigma fun I : Finset (Fin n) => twist |θ| (X (a #I))) ≤ 0
  simp only [fun b => len_twist_self _ (abs_nonneg θ) (h.bounded b), h.span_eq, ← mul_sum, ← r, ← hom_sigma]
  have q := len_twist_self (Λ ⊓ sub d.ker) (abs_nonneg θ) (inf_le_left.trans_within w)
  rw [Hom.map_inf, twist_sub, len_inf_of_le inf_le_right, Hom.map_inf, span_sub] at q
  nlinarith [len_mono_left ker (twist |θ| Λ) (le.trans_within (within_twist ..)), d.rk_exact (span Λ), abs_nonneg θ]
end SteinbergForms.Lifting.Rep

namespace SteinbergForms.Filling
open SteinbergRankThree (Bop)
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {S : Set Site}

namespace Fibre
variable (Y : Fibre n K) {D E F : Divisor n} {f g : Y.Germ}

def actGerm (D E : Divisor n) (g : Y.Germ) := Y.act D E (Classical.epsilon fun a => Y.Acts D E a ∧ ↑a = g)

variable {Y}
theorem actGerm_coe {a} (h : Y.Acts D E a) : Y.actGerm D E a = Y.act D E a :=
  have := Classical.epsilon_spec (p := fun b => Y.Acts D E b ∧ (b : Y.Germ) = a) ⟨a, h, rfl⟩
  Y.gauss.act_congr this.1 h (Filter.Germ.coe_eq.1 this.2)

theorem actGerm_add : f ∈ Y.sec Y.sites (E - D) → g ∈ Y.sec Y.sites (E - D) → Y.actGerm D E (f + g) = Y.actGerm D E f + Y.actGerm D E g := by
  rintro ⟨a, h, o, rfl⟩ ⟨b, k, p, rfl⟩
  rw [← Filter.Germ.coe_add, actGerm_coe (.add ⟨h.1, o⟩ ⟨k.1, p⟩), actGerm_coe ⟨h.1, o⟩, actGerm_coe ⟨k.1, p⟩, Y.act_add h.1 k.1 o p]
theorem actGerm_mul : f ∈ Y.sec Y.sites (F - E) → g ∈ Y.sec Y.sites (E - D) → Y.actGerm D F (f * g) = (Y.actGerm E F f).comp (Y.actGerm D E g) := by
  rintro ⟨a, h, o, rfl⟩ ⟨b, k, p, rfl⟩
  rw [← Filter.Germ.coe_mul, actGerm_coe (.mul ⟨h.1, o⟩ ⟨k.1, p⟩), actGerm_coe ⟨h.1, o⟩, actGerm_coe ⟨k.1, p⟩, Y.act_mul h.1 k.1 o p]
end Fibre

variable [NeZero n]

variable (n) in
def Divisor.hodge (a : Fin 2 → ℕ) : Divisor n := std n (a ·)

structure Cox.Action (A : Cox n) (Y : Fibre n K) (S : Set Site) where
  le : Y.sites ⊆ S
  res : A.R →+* Y.Germ
  unit : AddChar (Poles n) Y.Germ
  res_mem {D a} : a ∈ A.sec D → res a ∈ Y.sec S D.div
  unit_mem (D : Poles n) : unit D ∈ Y.sec S D.gap
  comm (a D) : Commute (res a) (unit D)

def Fibre.action [HasRationals K] (Y : Fibre n K) (u : Y.Monomials) {T} (c : T.Countable) (le : Y.sites ⊆ S) (l : S ∪ u.sites ⊆ T) (d : Disjoint S u.sites) :
    (Y.cox c).Action Y S :=
  ⟨le, (Y.germs T).subtype, u.unit, (Y.sec_anti (Set.union_subset_iff.1 l).1 ·), fun D => Y.sec_anti d.subset_compl_right (u.mem D),
    fun a D => Y.commute_germs (Y.germs_anti (Set.union_subset_iff.1 l).2 a.2) (Y.mem_germs (u.mem D))⟩

namespace Cox.Action
open Divisor (hodge)
variable {A B : Cox n} {Y : Fibre n K} (ρ : A.Action Y S) {a b : Fin 2 → ℕ} {s : A.Sum}

def comap (f : B.Hom A) : B.Action Y S := ⟨ρ.le, ρ.res.comp f.ring, ρ.unit, (ρ.res_mem <| f.mem ·), ρ.unit_mem, fun _ => ρ.comm _⟩

def eval : A.Sum →+* Y.Germ := AddMonoidAlgebra.liftNCRingHom ρ.res ρ.unit.toMonoidHom ρ.comm
@[simp] theorem eval_single (D a) : ρ.eval (.single D a) = ρ.res a * ρ.unit D := AddMonoidAlgebra.liftNC_single ..
theorem eval_mem {w φ} (h : s ∈ A.form w φ) : ρ.eval s ∈ Y.sec S (.std n (w ·)) := by
  suffices ∀ q : ℚ, ρ.eval (q • s) ∈ Y.sec S (.std n (w ·)) by simpa using this 1
  induction h using Submodule.span_induction with
  | mem s m =>
    obtain ⟨D, e, a, m, -, d, -, rfl⟩ := m
    intro q
    obtain ⟨f, i, o, r⟩ := Y.mul_mem_sec (ρ.res_mem ((A.sec D).smul_mem q m)) (ρ.unit_mem (D + .ofExp e)) rfl
    have p : 0 ≤ (Poles.ofExp e).div := sum_nonneg (s := univ) fun k _ =>
      Divisor.powers_nonneg (l := .coord k) (e := (Poles.ofExp e k ·)) (fun _ => Rat.cast_nonneg.2 (NNRat.coe_nonneg _)) univ
    have z : Y.gauss.height (Poles.ofExp e).div = 0 := (map_sum _ _ univ).trans (sum_eq_zero fun k _ => Y.height_powers k (Poles.ofExp e k ·) univ)
    refine ⟨f * 1, i.mul (Fibre.integral_iff.1 (z ▸ Y.gauss.vanishes_one p).integral) ?_, o.mul .one, by rw [mul_one, r, AddMonoidAlgebra.smul_single, eval_single]⟩
    rw [Poles.gap_apply, funext (Poles.deg_div _), funext d, map_add]; simp; abel
  | zero => simp
  | add _ _ _ _ a b => exact fun q => by rw [smul_add, map_add]; exact add_mem (a q) (b q)
  | smul _ _ _ a => exact fun q => by rw [smul_smul]; exact a _

theorem eval_hom (h : s ∈ A.scheme.nets.hom a b) : ρ.eval s ∈ Y.sec S (hodge n b - hodge n a) := by
  obtain rfl | ⟨d, rfl, m⟩ := Lifting.Forms.hom_cases h; · simp
  convert ρ.eval_mem m
  rw [hodge, hodge, ← map_sub]; congr 1; ext; simp

def rep : Lifting.Rep K A.scheme.nets.degrees fun a => Fin (Y.dim (hodge n a)) where
  act a b s := Y.actGerm (hodge n a) (hodge n b) (ρ.eval s)
  act_add h k := (congrArg _ (map_add ..)).trans (Y.actGerm_add (Y.sec_anti ρ.le (ρ.eval_hom h)) (Y.sec_anti ρ.le (ρ.eval_hom k)))
  act_mul h k := (congrArg _ (map_mul ..)).trans (Y.actGerm_mul (Y.sec_anti ρ.le (ρ.eval_hom h)) (Y.sec_anti ρ.le (ρ.eval_hom k)))

theorem exists_form (h : s ∈ A.scheme.nets.hom a b) :
    ∃ f, Y.Integral (hodge n b - hodge n a) f ∧ Off S f ∧ ↑f = ρ.eval s ∧ ρ.rep.act a b s = Y.act (hodge n a) (hodge n b) f :=
  let ⟨f, i, o, e⟩ := ρ.eval_hom h
  ⟨f, i, o, e, (congrArg _ e.symm).trans (Y.actGerm_coe ⟨i.1, o.mono ρ.le⟩)⟩

theorem rep_one (a) : ρ.rep.act a a 1 = Y.act (hodge n a) (hodge n a) 1 := (congrArg _ (map_one ρ.eval)).trans (Y.actGerm_coe (.one le_rfl))
theorem integral (h : s ∈ A.scheme.nets.hom a b) : (ρ.rep.act a b s).act (ball 0) ≤ ball 0 := let ⟨_, i, o, _, e⟩ := ρ.exists_form h; e ▸ Y.act_le i (o.mono ρ.le)

theorem stable : ρ.rep.Stable fun a => Y.frame (hodge n a) where
  mem h m := let ⟨_, i, o, _, e⟩ := ρ.exists_form h; e ▸ Frames.Acts.image_le ⟨i.1, o.mono ρ.le⟩ _ (Lin.Map.mem_image.2 ⟨_, m, rfl⟩)
  one {a _} m := by
    obtain ⟨z, -, rfl⟩ := Lin.Map.mem_image.1 m
    rw [rep_one]; exact congr($((Frames.Acts.one (Y := Y.toFrames) (le_refl (hodge n a))).one_comp) z)

theorem lattice : ρ.rep.Lattice (fun a => Y.frame (hodge n a)) fun a => lat (Y.frame (hodge n a)) :=
  ⟨ρ.stable, ⟨fun h m => ⟨(ρ.stable.map sub).mem h m.1, ρ.integral h ((mem_act _).2 ⟨_, m.2, rfl⟩)⟩, fun m => (ρ.stable.map sub).one m.1⟩, by simp, by simp⟩

end Cox.Action

end SteinbergForms.Filling

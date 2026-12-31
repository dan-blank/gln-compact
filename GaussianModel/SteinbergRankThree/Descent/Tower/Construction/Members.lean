import GaussianModel.RankTwo.Multipliers.Balls.Centre
import GaussianModel.RankTwo.BaseChange.ClassCalculus.Rulings
import GaussianModel.SteinbergRankThree.Descent.Tower.Axioms

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Surf SubsystemClass

variable {K L : Ground}

def Member.index (m : Member) : ℕ := ⌊m.scale 0 - 1⌋₊

def Member.ofIndex (n : ℕ) : Member := .of (n + 1) 1

@[simp] theorem Member.index_ofIndex (n) : (ofIndex n).index = n := by rw [index, ofIndex, of_zero (by positivity)]; simp

structure Origin₃ (K : Ground) where
  ground : Ground
  hom : ground.Hom K
  axioms : SteinbergRankThree.Descent.Tower.Axioms ground

namespace Origin₃
variable (O : Origin₃ K)

abbrev map (f : K.Hom L) : Origin₃ L := { O with hom := f.comp O.hom }

def member (m : Member) : (Fun K.k).Sub Unit := Fun.map O.hom.emb (O.axioms.member m.index)

def prod (s : Multiset Member) : Sys (Fun K.k) := (s.map fun m => sys ⊤ (O.member m)).prod

theorem prod_zero : O.prod 0 = 1 := rfl
theorem prod_cons (m s) : O.prod (m ::ₘ s) = sys ⊤ (O.member m) * O.prod s := by simp [prod]
theorem prod_add (s t) : O.prod (s + t) = O.prod s * O.prod t := by simp [prod]
theorem size_prod (s) : (O.prod s).size = 1 := by induction s using Multiset.induction <;> simp [prod_zero, prod_cons, *]
theorem member_map (f : K.Hom L) (m) : (O.map f).member m = Fun.map f.emb (O.member m) := by simp only [member, Ground.Hom.comp_emb, Balls.map_comp]; rfl

theorem prod_map (f : K.Hom L) (s) : (O.map f).prod s = (Fun.map f.emb).sysMap (O.prod s) := by
  induction s using Multiset.induction <;> simp [prod_zero, prod_cons, member_map, *]

theorem subsheaf_member (m) : K.S.V.Subsheaf (O.member m) := by
  obtain ⟨e, h⟩ := O.hom.change
  obtain ⟨f, b⟩ := O.axioms.subsheaf m.index
  rw [show O.member m = e.toPartialFieldEmb (O.axioms.member m.index) by rw [h]; rfl]
  exact ⟨e.field f, fun i => (e.bdl i f).2 (b i)⟩

theorem rk_member_lt (m) : rk (O.member m) < 1 := by
  rw [member, Emb.rk_eq]
  exact lt_of_not_ge fun h => O.axioms.ne_top m.index (eq_of_le_of_rk_le le_top (by simpa using h))

theorem fixed_member (m) : K.S.Fixed (sys ⊤ (O.member m)) :=
  fixed_sys.2 ⟨Class.top _, (O.subsheaf_member m).1, by simpa [exc] using O.rk_member_lt m, by simpa using O.subsheaf_member m⟩

theorem fixed_prod (s) : K.S.Fixed (O.prod s) := by
  induction s using Multiset.induction with
  | empty => exact .one
  | cons m s h => rw [prod_cons]; exact (O.fixed_member m).mul h

end Origin₃
end RankTwoForms

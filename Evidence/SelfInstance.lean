-- GENERATED — DO NOT EDIT.
--   Regenerate with: python3 docs/paper/tools/make_appendices.py
--   Source: the claim markers in every section file index.qmd includes.
import Evidence.Grades

/-!
# Evidence.SelfInstance — the paper, graded by its own model

Generated from the paper's claim markers: one entry per claim of the
reviewer's guide, in its order, with the claim's obligation id and
grade. The two theorems check by kernel evaluation that every claim's
grade is `Evidence.classify`'s verdict on it, under the
instantiation of `Evidence.Grades`: once admitting only the build as
corroborator, once admitting the reader's re-run of an argument too.
-/

namespace Evidence.SelfInstance

open Evidence.Grades

/-- The paper's claims in the guide's order: obligation id and grade. -/
def claims : List (String × Grade) := [
  ("abstract-engage", .given),  -- a
  ("abs-line", .anonymous),  -- b
  ("abs-grants", .given),  -- c
  ("abs-jointly-necessary", .mechanized),  -- d
  ("abs-arity", .reasoned),  -- e
  ("abs-grammar", .anonymous),  -- f
  ("gram-composition", .mechanized),  -- g
  ("gram-interval", .mechanized),  -- h
  ("gram-two-calculi", .mechanized),  -- i
  ("abs-demonstration", .mechanized),  -- j
  ("abs-liveness-retro", .anonymous),  -- k
  ("abs-break", .mechanized),  -- l
  ("abs-axioms", .mechanized),  -- m
  ("abs-guard", .given),  -- n
  ("intro-engage", .given),  -- o
  ("intro-setting", .given),  -- p
  ("intro-grants", .given),  -- q
  ("intro-thesis", .mechanized),  -- r
  ("intro-axes", .given),  -- s
  ("intro-provenance-frame", .given),  -- t
  ("intro-cells", .mechanized),  -- u
  ("intro-purpose", .given),  -- v
  ("intro-theorem-named", .mechanized),  -- w
  ("intro-instances-named", .mechanized),  -- x
  ("intro-the-line", .anonymous),  -- y
  ("intro-industry", .anonymous),  -- z
  ("intro-discipline-stated", .given),  -- aa
  ("intro-lifting", .anonymous),  -- ab
  ("intro-contributions", .anonymous),  -- ac
  ("intro-lifting", .mechanized),  -- ad
  ("intro-engine-status", .anonymous),  -- ae
  ("intro-contributions", .anonymous),  -- af
  ("intro-contributions", .anonymous),  -- ag
  ("asm-grants", .given),  -- ah
  ("asm-grant-one", .mechanized),  -- ai
  ("asm-deployed", .vouched),  -- aj
  ("asm-grant-two", .reasoned),  -- ak
  ("asm-count", .mechanized),  -- al
  ("asm-adversary", .given),  -- am
  ("asm-bounds", .given),  -- an
  ("model-engage", .given),  -- ao
  ("model-thread", .mechanized),  -- ap
  ("model-forced", .mechanized),  -- aq
  ("model-free", .reasoned),  -- ar
  ("char-engage", .given),  -- as
  ("char-legs", .mechanized),  -- at
  ("char-cap", .mechanized),  -- au
  ("char-write-once", .mechanized),  -- av
  ("char-main", .mechanized),  -- aw
  ("asm-pullback", .mechanized),  -- ax
  ("asm-pullback-reading", .reasoned),  -- ay
  ("char-limits", .mechanized),  -- az
  ("asm-priced", .reasoned),  -- ba
  ("char-noncrossing", .mechanized),  -- bb
  ("char-representation", .mechanized),  -- bc
  ("char-owners", .mechanized),  -- bd
  ("char-uniqueness", .mechanized),  -- be
  ("char-rank", .mechanized),  -- bf
  ("char-cube", .mechanized),  -- bg
  ("char-complete", .mechanized),  -- bh
  ("char-three", .reasoned),  -- bi
  ("char-error", .reasoned),  -- bj
  ("char-prior", .vouched),  -- bk
  ("rep-engage", .mechanized),  -- bl
  ("rep-faces", .mechanized),  -- bm
  ("rep-eon", .vouched),  -- bn
  ("rep-repair", .mechanized),  -- bo
  ("rep-exits", .vouched),  -- bp
  ("rep-representation", .mechanized),  -- bq
  ("rep-asymmetry", .mechanized),  -- br
  ("rep-open", .mechanized),  -- bs
  ("instances-engage", .given),  -- bt
  ("inst-class-named", .anonymous),  -- bu
  ("inst-class-named", .mechanized),  -- bv
  ("inst-class", .given),  -- bw
  ("inst-class", .mechanized),  -- bx
  ("inst-class", .anonymous),  -- by
  ("inst-class", .anonymous),  -- bz
  ("inst-axes", .mechanized),  -- ca
  ("inst-constructed", .mechanized),  -- cb
  ("inst-bound", .reasoned),  -- cc
  ("inst-bound", .mechanized),  -- cd
  ("inst-bound", .anonymous),  -- ce
  ("inst-consistency", .anonymous),  -- cf
  ("inst-scale", .anonymous),  -- cg
  ("inst-currency", .reasoned),  -- ch
  ("inst-currency", .mechanized),  -- ci
  ("inst-currency", .anonymous),  -- cj
  ("inst-why-eusynoptic-proofs", .reasoned),  -- ck
  ("inst-ads-line", .anonymous),  -- cl
  ("inst-practical-natural", .anonymous),  -- cm
  ("inst-identity", .mechanized),  -- cn
  ("inst-identity", .anonymous),  -- co
  ("inst-identity-residue", .reasoned),  -- cp
  ("inst-identity-joint", .mechanized),  -- cq
  ("inst-surety", .mechanized),  -- cr
  ("inst-ceiling-nesting", .mechanized),  -- cs
  ("inst-ceiling-objective", .reasoned),  -- ct
  ("self-instance-guard", .given),  -- cu
  ("self-instance-classify", .reasoned),  -- cv
  ("self-instance-basis", .mechanized),  -- cw
  ("self-instance-classify", .reasoned),  -- cx
  ("related-work-engage", .given),  -- cy
  ("rw-question-not-posed", .anonymous),  -- cz
  ("rw-by-coordinate", .anonymous),  -- da
  ("rw-concession", .anonymous),  -- db
  ("rw-concession", .reasoned),  -- dc
  ("rw-trust-literatures", .anonymous),  -- dd
  ("rw-near-compositions", .anonymous),  -- de
  ("rw-near-compositions", .mechanized),  -- df
  ("rw-lifting", .anonymous),  -- dg
  ("rw-lifting", .mechanized),  -- dh
  ("field-engage", .given),  -- di
  ("field-table", .anonymous),  -- dj
  ("field-nix", .anonymous),  -- dk
  ("field-nix", .reasoned),  -- dl
  ("field-table", .anonymous),  -- dm
  ("field-table", .reasoned),  -- dn
  ("scope-guard", .mechanized),  -- do
  ("scope-guard", .reasoned),  -- dp
  ("scope-guard", .anonymous),  -- dq
  ("scope-engage", .given),  -- dr
  ("scope-guard", .anonymous),  -- ds
  ("scope-guard", .reasoned),  -- dt
  ("scope-guard", .reasoned),  -- du
  ("scope-guard", .given),  -- dv
  ("scope-one-message", .anonymous),  -- dw
  ("scope-no-prover", .reasoned),  -- dx
  ("scope-polynomial-stratum", .reasoned),  -- dy
  ("scope-polynomial-stratum", .mechanized),  -- dz
  ("scope-binding", .mechanized),  -- ea
  ("scope-representation-reading", .mechanized),  -- eb
  ("scope-classifies-nothing", .anonymous),  -- ec
  ("scope-commitment-source", .reasoned),  -- ed
  ("scope-commitment-source", .mechanized),  -- ee
  ("scope-commitment-source", .reasoned),  -- ef
  ("scope-commitment-source", .anonymous),  -- eg
  ("scope-one-vouch", .mechanized),  -- eh
  ("scope-out", .given),  -- ei
  ("future-work-engage", .given),  -- ej
  ("fw-tree-records", .reasoned),  -- ek
  ("fw-tree-records", .given),  -- el
  ("fw-crypto", .mechanized),  -- em
  ("fw-crypto", .given),  -- en
  ("fw-crypto", .anonymous),  -- eo
  ("fw-distsys", .reasoned),  -- ep
  ("fw-distsys", .given),  -- eq
  ("fw-distsys", .anonymous),  -- er
  ("fw-db-kr", .anonymous),  -- es
  ("fw-epistemic", .anonymous),  -- et
  ("fw-lifting", .mechanized),  -- eu
  ("fw-lifting", .given),  -- ev
  ("fw-growth-model", .anonymous),  -- ew
  ("fw-security", .given),  -- ex
  ("fw-engine", .anonymous),  -- ey
  ("fw-law", .anonymous),  -- ez
  ("fw-companions", .given),  -- fa
  ("conclusion-engage", .mechanized),  -- fb
  ("conclusion-engage", .given),  -- fc
  ("concl-the-line-closed", .given),  -- fd
  ("ack-write", .given),  -- fe
  ("ack-write", .anonymous)  -- ff
]

/-- **The grades are the classifier's verdicts, admitting only the
    build.** Given claims are given, anonymous ones
    unestablished, vouched and reasoned ones vouched, mechanized ones
    closed. -/
theorem grades_machineOnly :
    verdicts machineOnly claims = claims.map (fun c => c.2.bucket false) := by
  decide +kernel

/-- **The grades are the classifier's verdicts, admitting the reader's
    re-run.** As `grades_machineOnly`, except that reasoned claims
    are closed. -/
theorem grades_readerAdmitting :
    verdicts readerAdmitting claims = claims.map (fun c => c.2.bucket true) := by
  decide +kernel

end Evidence.SelfInstance

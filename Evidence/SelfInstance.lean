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
  ("asm-grants", .mechanized),  -- ah
  ("asm-count", .mechanized),  -- ai
  ("asm-grant-one", .mechanized),  -- aj
  ("asm-openers", .reasoned),  -- ak
  ("asm-pullback", .mechanized),  -- al
  ("asm-pullback-reading", .reasoned),  -- am
  ("asm-certified", .mechanized),  -- an
  ("asm-transfer", .anonymous),  -- ao
  ("asm-grant-two", .reasoned),  -- ap
  ("asm-priced", .reasoned),  -- aq
  ("asm-bounds", .reasoned),  -- ar
  ("model-engage", .given),  -- as
  ("model-thread", .mechanized),  -- at
  ("model-forced", .mechanized),  -- au
  ("model-free", .reasoned),  -- av
  ("char-engage", .given),  -- aw
  ("char-legs", .mechanized),  -- ax
  ("char-cap", .mechanized),  -- ay
  ("char-write-once", .mechanized),  -- az
  ("char-main", .mechanized),  -- ba
  ("char-limits", .mechanized),  -- bb
  ("char-noncrossing", .mechanized),  -- bc
  ("char-representation", .mechanized),  -- bd
  ("char-owners", .mechanized),  -- be
  ("char-uniqueness", .mechanized),  -- bf
  ("char-rank", .mechanized),  -- bg
  ("char-cube", .mechanized),  -- bh
  ("char-complete", .mechanized),  -- bi
  ("char-prior", .vouched),  -- bj
  ("corollaries-engage", .given),  -- bk
  ("cor-eon", .mechanized),  -- bl
  ("cor-eon", .mechanized),  -- bm
  ("cor-eon", .anonymous),  -- bn
  ("cor-ealm", .mechanized),  -- bo
  ("cor-calm-cap", .mechanized),  -- bp
  ("cor-calm-cap", .reasoned),  -- bq
  ("cor-calm-cap", .anonymous),  -- br
  ("cor-restriction", .mechanized),  -- bs
  ("cor-break", .mechanized),  -- bt
  ("cor-eusynopsis-not-axis", .mechanized),  -- bu
  ("cor-eusynopsis-not-axis", .reasoned),  -- bv
  ("cor-forced-minimal", .reasoned),  -- bw
  ("cor-laws-proved", .mechanized),  -- bx
  ("cor-lifting", .mechanized),  -- by
  ("instances-engage", .given),  -- bz
  ("inst-class-named", .anonymous),  -- ca
  ("inst-class-named", .mechanized),  -- cb
  ("inst-class", .given),  -- cc
  ("inst-class", .mechanized),  -- cd
  ("inst-class", .anonymous),  -- ce
  ("inst-class", .anonymous),  -- cf
  ("inst-axes", .mechanized),  -- cg
  ("inst-constructed", .mechanized),  -- ch
  ("inst-bound", .reasoned),  -- ci
  ("inst-bound", .mechanized),  -- cj
  ("inst-bound", .anonymous),  -- ck
  ("inst-consistency", .anonymous),  -- cl
  ("inst-scale", .anonymous),  -- cm
  ("inst-currency", .reasoned),  -- cn
  ("inst-currency", .mechanized),  -- co
  ("inst-currency", .anonymous),  -- cp
  ("inst-why-eusynoptic-proofs", .reasoned),  -- cq
  ("inst-ads-line", .anonymous),  -- cr
  ("inst-practical-natural", .anonymous),  -- cs
  ("inst-identity", .mechanized),  -- ct
  ("inst-identity", .anonymous),  -- cu
  ("inst-identity-residue", .reasoned),  -- cv
  ("inst-identity-joint", .mechanized),  -- cw
  ("inst-surety", .mechanized),  -- cx
  ("inst-ceiling-nesting", .mechanized),  -- cy
  ("inst-ceiling-objective", .reasoned),  -- cz
  ("self-instance-guard", .given),  -- da
  ("self-instance-classify", .reasoned),  -- db
  ("self-instance-basis", .mechanized),  -- dc
  ("self-instance-classify", .reasoned),  -- dd
  ("related-work-engage", .given),  -- de
  ("rw-question-not-posed", .anonymous),  -- df
  ("rw-by-coordinate", .anonymous),  -- dg
  ("rw-concession", .anonymous),  -- dh
  ("rw-concession", .reasoned),  -- di
  ("rw-trust-literatures", .anonymous),  -- dj
  ("rw-near-compositions", .anonymous),  -- dk
  ("rw-near-compositions", .mechanized),  -- dl
  ("rw-lifting", .anonymous),  -- dm
  ("rw-lifting", .mechanized),  -- dn
  ("field-engage", .given),  -- do
  ("field-table", .anonymous),  -- dp
  ("field-nix", .anonymous),  -- dq
  ("field-nix", .reasoned),  -- dr
  ("field-table", .anonymous),  -- ds
  ("field-table", .reasoned),  -- dt
  ("scope-guard", .mechanized),  -- du
  ("scope-guard", .reasoned),  -- dv
  ("scope-guard", .anonymous),  -- dw
  ("scope-engage", .given),  -- dx
  ("scope-guard", .anonymous),  -- dy
  ("scope-guard", .reasoned),  -- dz
  ("scope-guard", .reasoned),  -- ea
  ("scope-guard", .given),  -- eb
  ("scope-one-message", .anonymous),  -- ec
  ("scope-no-prover", .reasoned),  -- ed
  ("scope-polynomial-stratum", .reasoned),  -- ee
  ("scope-polynomial-stratum", .mechanized),  -- ef
  ("scope-binding", .mechanized),  -- eg
  ("scope-representation-reading", .mechanized),  -- eh
  ("scope-classifies-nothing", .anonymous),  -- ei
  ("scope-commitment-source", .reasoned),  -- ej
  ("scope-commitment-source", .mechanized),  -- ek
  ("scope-commitment-source", .reasoned),  -- el
  ("scope-commitment-source", .anonymous),  -- em
  ("scope-one-vouch", .mechanized),  -- en
  ("scope-out", .given),  -- eo
  ("future-work-engage", .given),  -- ep
  ("fw-tree-records", .reasoned),  -- eq
  ("fw-tree-records", .given),  -- er
  ("fw-crypto", .mechanized),  -- es
  ("fw-crypto", .given),  -- et
  ("fw-crypto", .anonymous),  -- eu
  ("fw-distsys", .reasoned),  -- ev
  ("fw-distsys", .given),  -- ew
  ("fw-distsys", .anonymous),  -- ex
  ("fw-db-kr", .anonymous),  -- ey
  ("fw-epistemic", .anonymous),  -- ez
  ("fw-lifting", .mechanized),  -- fa
  ("fw-lifting", .given),  -- fb
  ("fw-growth-model", .anonymous),  -- fc
  ("fw-security", .given),  -- fd
  ("fw-engine", .anonymous),  -- fe
  ("fw-law", .anonymous),  -- ff
  ("fw-companions", .given),  -- fg
  ("conclusion-engage", .mechanized),  -- fh
  ("conclusion-engage", .given),  -- fi
  ("concl-the-line-closed", .given),  -- fj
  ("ack-write", .given),  -- fk
  ("ack-write", .anonymous)  -- fl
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

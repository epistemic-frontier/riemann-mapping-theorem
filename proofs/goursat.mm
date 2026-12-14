${
  $d x y r $.
  $d x X $.
  $d x Y $.
  $d x R $.
  $d x W $.
  $d y X $.
  $d y Y $.
  $d y R $.
  $d y W $.
  $d r X $.
  $d r Y $.
  $d r R $.
  $d r W $.
  rmgoursseed.1 $e |- ( ph -> X e. RR ) $.
  rmgoursseed.2 $e |- ( ph -> Y e. RR ) $.
  rmgoursseed.3 $e |- ( ph -> R e. RR+ ) $.
  rmgoursseed.4 $e |- ( ph -> <. X , Y , R >. e. W ) $.
  $( One explicit bad square suffices to start the construction. $)
  rmgoursseed $p |- ( ph -> E. x e. RR E. y e. RR E. r e. RR+ <. x , y , r >.
    e. W ) $=
    wph cX cr wcel cY cr wcel cR crp wcel w3a cX cY cR cotp cW wcel vx cv vy
      cv vr cv cotp cW wcel vr crp wrex vy cr wrex vx cr wrex wph cX cr wcel
      cY cr wcel cR crp wcel rmgoursseed.1 rmgoursseed.2 rmgoursseed.3 3jca
      rmgoursseed.4 vx cv vy cv vr cv cotp cW wcel cX cY cR cotp cW wcel cX vy
      cv vr cv cotp cW wcel cX cY vr cv cotp cW wcel vx vy vr cX cY cR cr cr
      crp vx cv cX wceq vx cv vy cv vr cv cotp cX vy cv vr cv cotp cW vx cv cX
      wceq vx cv cX vy cv vy cv vr cv vr cv vx cv cX wceq id vy cv vy cv wceq
      vx cv cX wceq vy cv eqid a1i vr cv vr cv wceq vx cv cX wceq vr cv eqid
      a1i oteq123d eleq1d vy cv cY wceq cX vy cv vr cv cotp cX cY vr cv cotp
      cW vy cv cY wceq cX cX vy cv cY vr cv vr cv cX cX wceq vy cv cY wceq cX
      eqid a1i vy cv cY wceq id vr cv vr cv wceq vy cv cY wceq vr cv eqid a1i
      oteq123d eleq1d vr cv cR wceq cX cY vr cv cotp cX cY cR cotp cW vr cv cR
      wceq cX cX cY cY vr cv cR cX cX wceq vr cv cR wceq cX eqid a1i cY cY
      wceq vr cv cR wceq cY eqid a1i vr cv cR wceq id oteq123d eleq1d rspc3ev
      syl2anc $.
$}

${
  $d i j h t z x y r e a b $.
  $d i A $.
  $d i F $.
  $d i T $.
  $d i X $.
  $d i Y $.
  $d i R $.
  $d j A $.
  $d j F $.
  $d j T $.
  $d j X $.
  $d j Y $.
  $d j R $.
  $d h A $.
  $d h F $.
  $d h T $.
  $d h X $.
  $d h Y $.
  $d h R $.
  $d t A $.
  $d t F $.
  $d t T $.
  $d t X $.
  $d t Y $.
  $d t R $.
  $d z A $.
  $d z F $.
  $d z T $.
  $d z X $.
  $d z Y $.
  $d z R $.
  $d x A $.
  $d x F $.
  $d x T $.
  $d x X $.
  $d x Y $.
  $d x R $.
  $d y A $.
  $d y F $.
  $d y T $.
  $d y X $.
  $d y Y $.
  $d y R $.
  $d r A $.
  $d r F $.
  $d r T $.
  $d r X $.
  $d r Y $.
  $d r R $.
  $d e A $.
  $d e F $.
  $d e T $.
  $d e X $.
  $d e Y $.
  $d e R $.
  $d a A $.
  $d a F $.
  $d a T $.
  $d a X $.
  $d a Y $.
  $d a R $.
  $d b A $.
  $d b F $.
  $d b T $.
  $d b X $.
  $d b Y $.
  $d b R $.
  $d x ph $.
  $d y ph $.
  $d r ph $.
  $d e ph $.
  $d a ph $.
  $d b ph $.
  rmgoursbound.1 $e |- ( ph -> X e. RR ) $.
  rmgoursbound.2 $e |- ( ph -> Y e. RR ) $.
  rmgoursbound.3 $e |- ( ph -> R e. RR+ ) $.
  rmgoursbound.4 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmgoursbound.5 $e |- ( ph -> F : A --> CC ) $.
  rmgoursbound.6 $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmgoursbound.7 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R ) )
    /\ ( Im ` z ) e. ( Y [,] ( Y + R ) ) ) } C_ A ) $.
  rmgoursbound.8 $e |- ( ph -> T e. RR+ ) $.
  $( The circulation is bounded by every positive multiple of the area. $)
  rmgoursbound $p |- ( ph -> ( abs ` ( ( S. ( X [,] ( X + R ) ) ( F ` ( t + (
    _i x. Y ) ) ) _d t - S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. ( Y + R )
    ) ) ) _d t ) + ( _i x. ( S. ( Y [,] ( Y + R ) ) ( F ` ( ( X + R ) + ( _i
    x. t ) ) ) _d t - S. ( Y [,] ( Y + R ) ) ( F ` ( X + ( _i x. t ) ) ) _d t
    ) ) ) ) <_ ( T x. ( R ^ 2 ) ) ) $=
    wph vz vt cA cR cT vh vi vj cF cX cY rmgoursbound.1 rmgoursbound.2
      rmgoursbound.3 rmgoursbound.7 wph cX cY cR cotp vz cv cre cfv vi cv vi
      cv vh cv caddc co cicc co wcel vz cv cim cfv vj cv vj cv vh cv caddc co
      cicc co wcel wa vz cc crab cA wss vt vi cv vi cv vh cv caddc co cicc co
      vt cv ci vj cv cmul co caddc co cF cfv citg vt vi cv vi cv vh cv caddc
      co cicc co vt cv ci vj cv vh cv caddc co cmul co caddc co cF cfv citg
      cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi cv vh cv caddc co ci
      vt cv cmul co caddc co cF cfv citg vt vj cv vj cv vh cv caddc co cicc co
      vi cv ci vt cv cmul co caddc co cF cfv citg cmin co cmul co caddc co
      cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa vi vj vh coprab wcel
      vx cv vy cv vr cv cotp vz cv cre cfv vi cv vi cv vh cv caddc co cicc co
      wcel vz cv cim cfv vj cv vj cv vh cv caddc co cicc co wcel wa vz cc crab
      cA wss vt vi cv vi cv vh cv caddc co cicc co vt cv ci vj cv cmul co
      caddc co cF cfv citg vt vi cv vi cv vh cv caddc co cicc co vt cv ci vj
      cv vh cv caddc co cmul co caddc co cF cfv citg cmin co ci vt vj cv vj cv
      vh cv caddc co cicc co vi cv vh cv caddc co ci vt cv cmul co caddc co cF
      cfv citg vt vj cv vj cv vh cv caddc co cicc co vi cv ci vt cv cmul co
      caddc co cF cfv citg cmin co cmul co caddc co cabs cfv cT vh cv c2 cexp
      co cmul co cle wbr wn wa vi vj vh coprab wcel vr cv ve cv clt wbr va cv
      vx cv vx cv vr cv caddc co cicc co wcel vb cv vy cv vy cv vr cv caddc co
      cicc co wcel wa w3a vr crp wrex vy cr wrex vx cr wrex ve crp wral vb cr
      wrex va cr wrex wph cX cY cR cotp vz cv cre cfv vi cv vi cv vh cv caddc
      co cicc co wcel vz cv cim cfv vj cv vj cv vh cv caddc co cicc co wcel wa
      vz cc crab cA wss vt vi cv vi cv vh cv caddc co cicc co vt cv ci vj cv
      cmul co caddc co cF cfv citg vt vi cv vi cv vh cv caddc co cicc co vt cv
      ci vj cv vh cv caddc co cmul co caddc co cF cfv citg cmin co ci vt vj cv
      vj cv vh cv caddc co cicc co vi cv vh cv caddc co ci vt cv cmul co caddc
      co cF cfv citg vt vj cv vj cv vh cv caddc co cicc co vi cv ci vt cv cmul
      co caddc co cF cfv citg cmin co cmul co caddc co cabs cfv cT vh cv c2
      cexp co cmul co cle wbr wn wa vi vj vh coprab wcel wa vx vy ve vz cv cre
      cfv vi cv vi cv vh cv caddc co cicc co wcel vz cv cim cfv vj cv vj cv vh
      cv caddc co cicc co wcel wa vz cc crab cA wss vt vi cv vi cv vh cv caddc
      co cicc co vt cv ci vj cv cmul co caddc co cF cfv citg vt vi cv vi cv vh
      cv caddc co cicc co vt cv ci vj cv vh cv caddc co cmul co caddc co cF
      cfv citg cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi cv vh cv
      caddc co ci vt cv cmul co caddc co cF cfv citg vt vj cv vj cv vh cv
      caddc co cicc co vi cv ci vt cv cmul co caddc co cF cfv citg cmin co
      cmul co caddc co cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa vi
      vj vh coprab vr va vb wph cX cY cR cotp vz cv cre cfv vi cv vi cv vh cv
      caddc co cicc co wcel vz cv cim cfv vj cv vj cv vh cv caddc co cicc co
      wcel wa vz cc crab cA wss vt vi cv vi cv vh cv caddc co cicc co vt cv ci
      vj cv cmul co caddc co cF cfv citg vt vi cv vi cv vh cv caddc co cicc co
      vt cv ci vj cv vh cv caddc co cmul co caddc co cF cfv citg cmin co ci vt
      vj cv vj cv vh cv caddc co cicc co vi cv vh cv caddc co ci vt cv cmul co
      caddc co cF cfv citg vt vj cv vj cv vh cv caddc co cicc co vi cv ci vt
      cv cmul co caddc co cF cfv citg cmin co cmul co caddc co cabs cfv cT vh
      cv c2 cexp co cmul co cle wbr wn wa vi vj vh coprab wcel wa vx vy cR vz
      cv cre cfv vi cv vi cv vh cv caddc co cicc co wcel vz cv cim cfv vj cv
      vj cv vh cv caddc co cicc co wcel wa vz cc crab cA wss vt vi cv vi cv vh
      cv caddc co cicc co vt cv ci vj cv cmul co caddc co cF cfv citg vt vi cv
      vi cv vh cv caddc co cicc co vt cv ci vj cv vh cv caddc co cmul co caddc
      co cF cfv citg cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi cv vh
      cv caddc co ci vt cv cmul co caddc co cF cfv citg vt vj cv vj cv vh cv
      caddc co cicc co vi cv ci vt cv cmul co caddc co cF cfv citg cmin co
      cmul co caddc co cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa vi
      vj vh coprab cX cY vr wph cX cr wcel cX cY cR cotp vz cv cre cfv vi cv
      vi cv vh cv caddc co cicc co wcel vz cv cim cfv vj cv vj cv vh cv caddc
      co cicc co wcel wa vz cc crab cA wss vt vi cv vi cv vh cv caddc co cicc
      co vt cv ci vj cv cmul co caddc co cF cfv citg vt vi cv vi cv vh cv
      caddc co cicc co vt cv ci vj cv vh cv caddc co cmul co caddc co cF cfv
      citg cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi cv vh cv caddc
      co ci vt cv cmul co caddc co cF cfv citg vt vj cv vj cv vh cv caddc co
      cicc co vi cv ci vt cv cmul co caddc co cF cfv citg cmin co cmul co
      caddc co cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa vi vj vh
      coprab wcel rmgoursbound.1 adantr wph cY cr wcel cX cY cR cotp vz cv cre
      cfv vi cv vi cv vh cv caddc co cicc co wcel vz cv cim cfv vj cv vj cv vh
      cv caddc co cicc co wcel wa vz cc crab cA wss vt vi cv vi cv vh cv caddc
      co cicc co vt cv ci vj cv cmul co caddc co cF cfv citg vt vi cv vi cv vh
      cv caddc co cicc co vt cv ci vj cv vh cv caddc co cmul co caddc co cF
      cfv citg cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi cv vh cv
      caddc co ci vt cv cmul co caddc co cF cfv citg vt vj cv vj cv vh cv
      caddc co cicc co vi cv ci vt cv cmul co caddc co cF cfv citg cmin co
      cmul co caddc co cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa vi
      vj vh coprab wcel rmgoursbound.2 adantr wph cR crp wcel cX cY cR cotp vz
      cv cre cfv vi cv vi cv vh cv caddc co cicc co wcel vz cv cim cfv vj cv
      vj cv vh cv caddc co cicc co wcel wa vz cc crab cA wss vt vi cv vi cv vh
      cv caddc co cicc co vt cv ci vj cv cmul co caddc co cF cfv citg vt vi cv
      vi cv vh cv caddc co cicc co vt cv ci vj cv vh cv caddc co cmul co caddc
      co cF cfv citg cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi cv vh
      cv caddc co ci vt cv cmul co caddc co cF cfv citg vt vj cv vj cv vh cv
      caddc co cicc co vi cv ci vt cv cmul co caddc co cF cfv citg cmin co
      cmul co caddc co cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa vi
      vj vh coprab wcel rmgoursbound.3 adantr wph cX cY cR cotp vz cv cre cfv
      vi cv vi cv vh cv caddc co cicc co wcel vz cv cim cfv vj cv vj cv vh cv
      caddc co cicc co wcel wa vz cc crab cA wss vt vi cv vi cv vh cv caddc co
      cicc co vt cv ci vj cv cmul co caddc co cF cfv citg vt vi cv vi cv vh cv
      caddc co cicc co vt cv ci vj cv vh cv caddc co cmul co caddc co cF cfv
      citg cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi cv vh cv caddc
      co ci vt cv cmul co caddc co cF cfv citg vt vj cv vj cv vh cv caddc co
      cicc co vi cv ci vt cv cmul co caddc co cF cfv citg cmin co cmul co
      caddc co cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa vi vj vh
      coprab wcel simpr rmgoursseed wph cX cY cR cotp vz cv cre cfv vi cv vi
      cv vh cv caddc co cicc co wcel vz cv cim cfv vj cv vj cv vh cv caddc co
      cicc co wcel wa vz cc crab cA wss vt vi cv vi cv vh cv caddc co cicc co
      vt cv ci vj cv cmul co caddc co cF cfv citg vt vi cv vi cv vh cv caddc
      co cicc co vt cv ci vj cv vh cv caddc co cmul co caddc co cF cfv citg
      cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi cv vh cv caddc co ci
      vt cv cmul co caddc co cF cfv citg vt vj cv vj cv vh cv caddc co cicc co
      vi cv ci vt cv cmul co caddc co cF cfv citg cmin co cmul co caddc co
      cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa vi vj vh coprab wcel
      wa vx cv cr wcel vy cv cr wcel vr cv crp wcel w3a wa vx cv vy cv vr cv
      cotp vz cv cre cfv vi cv vi cv vh cv caddc co cicc co wcel vz cv cim cfv
      vj cv vj cv vh cv caddc co cicc co wcel wa vz cc crab cA wss vt vi cv vi
      cv vh cv caddc co cicc co vt cv ci vj cv cmul co caddc co cF cfv citg vt
      vi cv vi cv vh cv caddc co cicc co vt cv ci vj cv vh cv caddc co cmul co
      caddc co cF cfv citg cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi
      cv vh cv caddc co ci vt cv cmul co caddc co cF cfv citg vt vj cv vj cv
      vh cv caddc co cicc co vi cv ci vt cv cmul co caddc co cF cfv citg cmin
      co cmul co caddc co cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa
      vi vj vh coprab wcel vx cv vy cv vr cv c2 cdiv co cotp vz cv cre cfv vi
      cv vi cv vh cv caddc co cicc co wcel vz cv cim cfv vj cv vj cv vh cv
      caddc co cicc co wcel wa vz cc crab cA wss vt vi cv vi cv vh cv caddc co
      cicc co vt cv ci vj cv cmul co caddc co cF cfv citg vt vi cv vi cv vh cv
      caddc co cicc co vt cv ci vj cv vh cv caddc co cmul co caddc co cF cfv
      citg cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi cv vh cv caddc
      co ci vt cv cmul co caddc co cF cfv citg vt vj cv vj cv vh cv caddc co
      cicc co vi cv ci vt cv cmul co caddc co cF cfv citg cmin co cmul co
      caddc co cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa vi vj vh
      coprab wcel vx cv vr cv c2 cdiv co caddc co vy cv vr cv c2 cdiv co cotp
      vz cv cre cfv vi cv vi cv vh cv caddc co cicc co wcel vz cv cim cfv vj
      cv vj cv vh cv caddc co cicc co wcel wa vz cc crab cA wss vt vi cv vi cv
      vh cv caddc co cicc co vt cv ci vj cv cmul co caddc co cF cfv citg vt vi
      cv vi cv vh cv caddc co cicc co vt cv ci vj cv vh cv caddc co cmul co
      caddc co cF cfv citg cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi
      cv vh cv caddc co ci vt cv cmul co caddc co cF cfv citg vt vj cv vj cv
      vh cv caddc co cicc co vi cv ci vt cv cmul co caddc co cF cfv citg cmin
      co cmul co caddc co cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa
      vi vj vh coprab wcel wo vx cv vy cv vr cv c2 cdiv co caddc co vr cv c2
      cdiv co cotp vz cv cre cfv vi cv vi cv vh cv caddc co cicc co wcel vz cv
      cim cfv vj cv vj cv vh cv caddc co cicc co wcel wa vz cc crab cA wss vt
      vi cv vi cv vh cv caddc co cicc co vt cv ci vj cv cmul co caddc co cF
      cfv citg vt vi cv vi cv vh cv caddc co cicc co vt cv ci vj cv vh cv
      caddc co cmul co caddc co cF cfv citg cmin co ci vt vj cv vj cv vh cv
      caddc co cicc co vi cv vh cv caddc co ci vt cv cmul co caddc co cF cfv
      citg vt vj cv vj cv vh cv caddc co cicc co vi cv ci vt cv cmul co caddc
      co cF cfv citg cmin co cmul co caddc co cabs cfv cT vh cv c2 cexp co
      cmul co cle wbr wn wa vi vj vh coprab wcel vx cv vr cv c2 cdiv co caddc
      co vy cv vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp vz cv cre cfv
      vi cv vi cv vh cv caddc co cicc co wcel vz cv cim cfv vj cv vj cv vh cv
      caddc co cicc co wcel wa vz cc crab cA wss vt vi cv vi cv vh cv caddc co
      cicc co vt cv ci vj cv cmul co caddc co cF cfv citg vt vi cv vi cv vh cv
      caddc co cicc co vt cv ci vj cv vh cv caddc co cmul co caddc co cF cfv
      citg cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi cv vh cv caddc
      co ci vt cv cmul co caddc co cF cfv citg vt vj cv vj cv vh cv caddc co
      cicc co vi cv ci vt cv cmul co caddc co cF cfv citg cmin co cmul co
      caddc co cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa vi vj vh
      coprab wcel wo wo wph cX cY cR cotp vz cv cre cfv vi cv vi cv vh cv
      caddc co cicc co wcel vz cv cim cfv vj cv vj cv vh cv caddc co cicc co
      wcel wa vz cc crab cA wss vt vi cv vi cv vh cv caddc co cicc co vt cv ci
      vj cv cmul co caddc co cF cfv citg vt vi cv vi cv vh cv caddc co cicc co
      vt cv ci vj cv vh cv caddc co cmul co caddc co cF cfv citg cmin co ci vt
      vj cv vj cv vh cv caddc co cicc co vi cv vh cv caddc co ci vt cv cmul co
      caddc co cF cfv citg vt vj cv vj cv vh cv caddc co cicc co vi cv ci vt
      cv cmul co caddc co cF cfv citg cmin co cmul co caddc co cabs cfv cT vh
      cv c2 cexp co cmul co cle wbr wn wa vi vj vh coprab wcel wa vx cv cr
      wcel vy cv cr wcel vr cv crp wcel w3a wa vx cv vy cv vr cv cotp vz cv
      cre cfv vi cv vi cv vh cv caddc co cicc co wcel vz cv cim cfv vj cv vj
      cv vh cv caddc co cicc co wcel wa vz cc crab cA wss vt vi cv vi cv vh cv
      caddc co cicc co vt cv ci vj cv cmul co caddc co cF cfv citg vt vi cv vi
      cv vh cv caddc co cicc co vt cv ci vj cv vh cv caddc co cmul co caddc co
      cF cfv citg cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi cv vh cv
      caddc co ci vt cv cmul co caddc co cF cfv citg vt vj cv vj cv vh cv
      caddc co cicc co vi cv ci vt cv cmul co caddc co cF cfv citg cmin co
      cmul co caddc co cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa vi
      vj vh coprab wcel wa vz vt cA vr cv cT vh vi vj cF vx cv vy cv wph cX cY
      cR cotp vz cv cre cfv vi cv vi cv vh cv caddc co cicc co wcel vz cv cim
      cfv vj cv vj cv vh cv caddc co cicc co wcel wa vz cc crab cA wss vt vi
      cv vi cv vh cv caddc co cicc co vt cv ci vj cv cmul co caddc co cF cfv
      citg vt vi cv vi cv vh cv caddc co cicc co vt cv ci vj cv vh cv caddc co
      cmul co caddc co cF cfv citg cmin co ci vt vj cv vj cv vh cv caddc co
      cicc co vi cv vh cv caddc co ci vt cv cmul co caddc co cF cfv citg vt vj
      cv vj cv vh cv caddc co cicc co vi cv ci vt cv cmul co caddc co cF cfv
      citg cmin co cmul co caddc co cabs cfv cT vh cv c2 cexp co cmul co cle
      wbr wn wa vi vj vh coprab wcel wa vx cv cr wcel vy cv cr wcel vr cv crp
      wcel w3a wa vx cv cr wcel vx cv vy cv vr cv cotp vz cv cre cfv vi cv vi
      cv vh cv caddc co cicc co wcel vz cv cim cfv vj cv vj cv vh cv caddc co
      cicc co wcel wa vz cc crab cA wss vt vi cv vi cv vh cv caddc co cicc co
      vt cv ci vj cv cmul co caddc co cF cfv citg vt vi cv vi cv vh cv caddc
      co cicc co vt cv ci vj cv vh cv caddc co cmul co caddc co cF cfv citg
      cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi cv vh cv caddc co ci
      vt cv cmul co caddc co cF cfv citg vt vj cv vj cv vh cv caddc co cicc co
      vi cv ci vt cv cmul co caddc co cF cfv citg cmin co cmul co caddc co
      cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa vi vj vh coprab wcel
      wph cX cY cR cotp vz cv cre cfv vi cv vi cv vh cv caddc co cicc co wcel
      vz cv cim cfv vj cv vj cv vh cv caddc co cicc co wcel wa vz cc crab cA
      wss vt vi cv vi cv vh cv caddc co cicc co vt cv ci vj cv cmul co caddc
      co cF cfv citg vt vi cv vi cv vh cv caddc co cicc co vt cv ci vj cv vh
      cv caddc co cmul co caddc co cF cfv citg cmin co ci vt vj cv vj cv vh cv
      caddc co cicc co vi cv vh cv caddc co ci vt cv cmul co caddc co cF cfv
      citg vt vj cv vj cv vh cv caddc co cicc co vi cv ci vt cv cmul co caddc
      co cF cfv citg cmin co cmul co caddc co cabs cfv cT vh cv c2 cexp co
      cmul co cle wbr wn wa vi vj vh coprab wcel wa vx cv cr wcel vy cv cr
      wcel vr cv crp wcel w3a wa vx cv cr wcel vy cv cr wcel vr cv crp wcel
      wph cX cY cR cotp vz cv cre cfv vi cv vi cv vh cv caddc co cicc co wcel
      vz cv cim cfv vj cv vj cv vh cv caddc co cicc co wcel wa vz cc crab cA
      wss vt vi cv vi cv vh cv caddc co cicc co vt cv ci vj cv cmul co caddc
      co cF cfv citg vt vi cv vi cv vh cv caddc co cicc co vt cv ci vj cv vh
      cv caddc co cmul co caddc co cF cfv citg cmin co ci vt vj cv vj cv vh cv
      caddc co cicc co vi cv vh cv caddc co ci vt cv cmul co caddc co cF cfv
      citg vt vj cv vj cv vh cv caddc co cicc co vi cv ci vt cv cmul co caddc
      co cF cfv citg cmin co cmul co caddc co cabs cfv cT vh cv c2 cexp co
      cmul co cle wbr wn wa vi vj vh coprab wcel wa vx cv cr wcel vy cv cr
      wcel vr cv crp wcel w3a simpr simp1d adantr wph cX cY cR cotp vz cv cre
      cfv vi cv vi cv vh cv caddc co cicc co wcel vz cv cim cfv vj cv vj cv vh
      cv caddc co cicc co wcel wa vz cc crab cA wss vt vi cv vi cv vh cv caddc
      co cicc co vt cv ci vj cv cmul co caddc co cF cfv citg vt vi cv vi cv vh
      cv caddc co cicc co vt cv ci vj cv vh cv caddc co cmul co caddc co cF
      cfv citg cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi cv vh cv
      caddc co ci vt cv cmul co caddc co cF cfv citg vt vj cv vj cv vh cv
      caddc co cicc co vi cv ci vt cv cmul co caddc co cF cfv citg cmin co
      cmul co caddc co cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa vi
      vj vh coprab wcel wa vx cv cr wcel vy cv cr wcel vr cv crp wcel w3a wa
      vy cv cr wcel vx cv vy cv vr cv cotp vz cv cre cfv vi cv vi cv vh cv
      caddc co cicc co wcel vz cv cim cfv vj cv vj cv vh cv caddc co cicc co
      wcel wa vz cc crab cA wss vt vi cv vi cv vh cv caddc co cicc co vt cv ci
      vj cv cmul co caddc co cF cfv citg vt vi cv vi cv vh cv caddc co cicc co
      vt cv ci vj cv vh cv caddc co cmul co caddc co cF cfv citg cmin co ci vt
      vj cv vj cv vh cv caddc co cicc co vi cv vh cv caddc co ci vt cv cmul co
      caddc co cF cfv citg vt vj cv vj cv vh cv caddc co cicc co vi cv ci vt
      cv cmul co caddc co cF cfv citg cmin co cmul co caddc co cabs cfv cT vh
      cv c2 cexp co cmul co cle wbr wn wa vi vj vh coprab wcel wph cX cY cR
      cotp vz cv cre cfv vi cv vi cv vh cv caddc co cicc co wcel vz cv cim cfv
      vj cv vj cv vh cv caddc co cicc co wcel wa vz cc crab cA wss vt vi cv vi
      cv vh cv caddc co cicc co vt cv ci vj cv cmul co caddc co cF cfv citg vt
      vi cv vi cv vh cv caddc co cicc co vt cv ci vj cv vh cv caddc co cmul co
      caddc co cF cfv citg cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi
      cv vh cv caddc co ci vt cv cmul co caddc co cF cfv citg vt vj cv vj cv
      vh cv caddc co cicc co vi cv ci vt cv cmul co caddc co cF cfv citg cmin
      co cmul co caddc co cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa
      vi vj vh coprab wcel wa vx cv cr wcel vy cv cr wcel vr cv crp wcel w3a
      wa vx cv cr wcel vy cv cr wcel vr cv crp wcel wph cX cY cR cotp vz cv
      cre cfv vi cv vi cv vh cv caddc co cicc co wcel vz cv cim cfv vj cv vj
      cv vh cv caddc co cicc co wcel wa vz cc crab cA wss vt vi cv vi cv vh cv
      caddc co cicc co vt cv ci vj cv cmul co caddc co cF cfv citg vt vi cv vi
      cv vh cv caddc co cicc co vt cv ci vj cv vh cv caddc co cmul co caddc co
      cF cfv citg cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi cv vh cv
      caddc co ci vt cv cmul co caddc co cF cfv citg vt vj cv vj cv vh cv
      caddc co cicc co vi cv ci vt cv cmul co caddc co cF cfv citg cmin co
      cmul co caddc co cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa vi
      vj vh coprab wcel wa vx cv cr wcel vy cv cr wcel vr cv crp wcel w3a
      simpr simp2d adantr wph cX cY cR cotp vz cv cre cfv vi cv vi cv vh cv
      caddc co cicc co wcel vz cv cim cfv vj cv vj cv vh cv caddc co cicc co
      wcel wa vz cc crab cA wss vt vi cv vi cv vh cv caddc co cicc co vt cv ci
      vj cv cmul co caddc co cF cfv citg vt vi cv vi cv vh cv caddc co cicc co
      vt cv ci vj cv vh cv caddc co cmul co caddc co cF cfv citg cmin co ci vt
      vj cv vj cv vh cv caddc co cicc co vi cv vh cv caddc co ci vt cv cmul co
      caddc co cF cfv citg vt vj cv vj cv vh cv caddc co cicc co vi cv ci vt
      cv cmul co caddc co cF cfv citg cmin co cmul co caddc co cabs cfv cT vh
      cv c2 cexp co cmul co cle wbr wn wa vi vj vh coprab wcel wa vx cv cr
      wcel vy cv cr wcel vr cv crp wcel w3a wa vr cv crp wcel vx cv vy cv vr
      cv cotp vz cv cre cfv vi cv vi cv vh cv caddc co cicc co wcel vz cv cim
      cfv vj cv vj cv vh cv caddc co cicc co wcel wa vz cc crab cA wss vt vi
      cv vi cv vh cv caddc co cicc co vt cv ci vj cv cmul co caddc co cF cfv
      citg vt vi cv vi cv vh cv caddc co cicc co vt cv ci vj cv vh cv caddc co
      cmul co caddc co cF cfv citg cmin co ci vt vj cv vj cv vh cv caddc co
      cicc co vi cv vh cv caddc co ci vt cv cmul co caddc co cF cfv citg vt vj
      cv vj cv vh cv caddc co cicc co vi cv ci vt cv cmul co caddc co cF cfv
      citg cmin co cmul co caddc co cabs cfv cT vh cv c2 cexp co cmul co cle
      wbr wn wa vi vj vh coprab wcel wph cX cY cR cotp vz cv cre cfv vi cv vi
      cv vh cv caddc co cicc co wcel vz cv cim cfv vj cv vj cv vh cv caddc co
      cicc co wcel wa vz cc crab cA wss vt vi cv vi cv vh cv caddc co cicc co
      vt cv ci vj cv cmul co caddc co cF cfv citg vt vi cv vi cv vh cv caddc
      co cicc co vt cv ci vj cv vh cv caddc co cmul co caddc co cF cfv citg
      cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi cv vh cv caddc co ci
      vt cv cmul co caddc co cF cfv citg vt vj cv vj cv vh cv caddc co cicc co
      vi cv ci vt cv cmul co caddc co cF cfv citg cmin co cmul co caddc co
      cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa vi vj vh coprab wcel
      wa vx cv cr wcel vy cv cr wcel vr cv crp wcel w3a wa vx cv cr wcel vy cv
      cr wcel vr cv crp wcel wph cX cY cR cotp vz cv cre cfv vi cv vi cv vh cv
      caddc co cicc co wcel vz cv cim cfv vj cv vj cv vh cv caddc co cicc co
      wcel wa vz cc crab cA wss vt vi cv vi cv vh cv caddc co cicc co vt cv ci
      vj cv cmul co caddc co cF cfv citg vt vi cv vi cv vh cv caddc co cicc co
      vt cv ci vj cv vh cv caddc co cmul co caddc co cF cfv citg cmin co ci vt
      vj cv vj cv vh cv caddc co cicc co vi cv vh cv caddc co ci vt cv cmul co
      caddc co cF cfv citg vt vj cv vj cv vh cv caddc co cicc co vi cv ci vt
      cv cmul co caddc co cF cfv citg cmin co cmul co caddc co cabs cfv cT vh
      cv c2 cexp co cmul co cle wbr wn wa vi vj vh coprab wcel wa vx cv cr
      wcel vy cv cr wcel vr cv crp wcel w3a simpr simp3d adantr wph cX cY cR
      cotp vz cv cre cfv vi cv vi cv vh cv caddc co cicc co wcel vz cv cim cfv
      vj cv vj cv vh cv caddc co cicc co wcel wa vz cc crab cA wss vt vi cv vi
      cv vh cv caddc co cicc co vt cv ci vj cv cmul co caddc co cF cfv citg vt
      vi cv vi cv vh cv caddc co cicc co vt cv ci vj cv vh cv caddc co cmul co
      caddc co cF cfv citg cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi
      cv vh cv caddc co ci vt cv cmul co caddc co cF cfv citg vt vj cv vj cv
      vh cv caddc co cicc co vi cv ci vt cv cmul co caddc co cF cfv citg cmin
      co cmul co caddc co cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa
      vi vj vh coprab wcel wa vx cv cr wcel vy cv cr wcel vr cv crp wcel w3a
      wa cF cA cc ccncf co wcel vx cv vy cv vr cv cotp vz cv cre cfv vi cv vi
      cv vh cv caddc co cicc co wcel vz cv cim cfv vj cv vj cv vh cv caddc co
      cicc co wcel wa vz cc crab cA wss vt vi cv vi cv vh cv caddc co cicc co
      vt cv ci vj cv cmul co caddc co cF cfv citg vt vi cv vi cv vh cv caddc
      co cicc co vt cv ci vj cv vh cv caddc co cmul co caddc co cF cfv citg
      cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi cv vh cv caddc co ci
      vt cv cmul co caddc co cF cfv citg vt vj cv vj cv vh cv caddc co cicc co
      vi cv ci vt cv cmul co caddc co cF cfv citg cmin co cmul co caddc co
      cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa vi vj vh coprab wcel
      wph cX cY cR cotp vz cv cre cfv vi cv vi cv vh cv caddc co cicc co wcel
      vz cv cim cfv vj cv vj cv vh cv caddc co cicc co wcel wa vz cc crab cA
      wss vt vi cv vi cv vh cv caddc co cicc co vt cv ci vj cv cmul co caddc
      co cF cfv citg vt vi cv vi cv vh cv caddc co cicc co vt cv ci vj cv vh
      cv caddc co cmul co caddc co cF cfv citg cmin co ci vt vj cv vj cv vh cv
      caddc co cicc co vi cv vh cv caddc co ci vt cv cmul co caddc co cF cfv
      citg vt vj cv vj cv vh cv caddc co cicc co vi cv ci vt cv cmul co caddc
      co cF cfv citg cmin co cmul co caddc co cabs cfv cT vh cv c2 cexp co
      cmul co cle wbr wn wa vi vj vh coprab wcel wa cF cA cc ccncf co wcel vx
      cv cr wcel vy cv cr wcel vr cv crp wcel w3a wph cF cA cc ccncf co wcel
      cX cY cR cotp vz cv cre cfv vi cv vi cv vh cv caddc co cicc co wcel vz
      cv cim cfv vj cv vj cv vh cv caddc co cicc co wcel wa vz cc crab cA wss
      vt vi cv vi cv vh cv caddc co cicc co vt cv ci vj cv cmul co caddc co cF
      cfv citg vt vi cv vi cv vh cv caddc co cicc co vt cv ci vj cv vh cv
      caddc co cmul co caddc co cF cfv citg cmin co ci vt vj cv vj cv vh cv
      caddc co cicc co vi cv vh cv caddc co ci vt cv cmul co caddc co cF cfv
      citg vt vj cv vj cv vh cv caddc co cicc co vi cv ci vt cv cmul co caddc
      co cF cfv citg cmin co cmul co caddc co cabs cfv cT vh cv c2 cexp co
      cmul co cle wbr wn wa vi vj vh coprab wcel wph cA cc cF rmgoursbound.5
      rmgoursbound.6 rmancn adantr adantr adantr wph cX cY cR cotp vz cv cre
      cfv vi cv vi cv vh cv caddc co cicc co wcel vz cv cim cfv vj cv vj cv vh
      cv caddc co cicc co wcel wa vz cc crab cA wss vt vi cv vi cv vh cv caddc
      co cicc co vt cv ci vj cv cmul co caddc co cF cfv citg vt vi cv vi cv vh
      cv caddc co cicc co vt cv ci vj cv vh cv caddc co cmul co caddc co cF
      cfv citg cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi cv vh cv
      caddc co ci vt cv cmul co caddc co cF cfv citg vt vj cv vj cv vh cv
      caddc co cicc co vi cv ci vt cv cmul co caddc co cF cfv citg cmin co
      cmul co caddc co cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa vi
      vj vh coprab wcel wa vx cv cr wcel vy cv cr wcel vr cv crp wcel w3a wa
      cT crp wcel vx cv vy cv vr cv cotp vz cv cre cfv vi cv vi cv vh cv caddc
      co cicc co wcel vz cv cim cfv vj cv vj cv vh cv caddc co cicc co wcel wa
      vz cc crab cA wss vt vi cv vi cv vh cv caddc co cicc co vt cv ci vj cv
      cmul co caddc co cF cfv citg vt vi cv vi cv vh cv caddc co cicc co vt cv
      ci vj cv vh cv caddc co cmul co caddc co cF cfv citg cmin co ci vt vj cv
      vj cv vh cv caddc co cicc co vi cv vh cv caddc co ci vt cv cmul co caddc
      co cF cfv citg vt vj cv vj cv vh cv caddc co cicc co vi cv ci vt cv cmul
      co caddc co cF cfv citg cmin co cmul co caddc co cabs cfv cT vh cv c2
      cexp co cmul co cle wbr wn wa vi vj vh coprab wcel wph cX cY cR cotp vz
      cv cre cfv vi cv vi cv vh cv caddc co cicc co wcel vz cv cim cfv vj cv
      vj cv vh cv caddc co cicc co wcel wa vz cc crab cA wss vt vi cv vi cv vh
      cv caddc co cicc co vt cv ci vj cv cmul co caddc co cF cfv citg vt vi cv
      vi cv vh cv caddc co cicc co vt cv ci vj cv vh cv caddc co cmul co caddc
      co cF cfv citg cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi cv vh
      cv caddc co ci vt cv cmul co caddc co cF cfv citg vt vj cv vj cv vh cv
      caddc co cicc co vi cv ci vt cv cmul co caddc co cF cfv citg cmin co
      cmul co caddc co cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa vi
      vj vh coprab wcel wa cT crp wcel vx cv cr wcel vy cv cr wcel vr cv crp
      wcel w3a wph cT crp wcel cX cY cR cotp vz cv cre cfv vi cv vi cv vh cv
      caddc co cicc co wcel vz cv cim cfv vj cv vj cv vh cv caddc co cicc co
      wcel wa vz cc crab cA wss vt vi cv vi cv vh cv caddc co cicc co vt cv ci
      vj cv cmul co caddc co cF cfv citg vt vi cv vi cv vh cv caddc co cicc co
      vt cv ci vj cv vh cv caddc co cmul co caddc co cF cfv citg cmin co ci vt
      vj cv vj cv vh cv caddc co cicc co vi cv vh cv caddc co ci vt cv cmul co
      caddc co cF cfv citg vt vj cv vj cv vh cv caddc co cicc co vi cv ci vt
      cv cmul co caddc co cF cfv citg cmin co cmul co caddc co cabs cfv cT vh
      cv c2 cexp co cmul co cle wbr wn wa vi vj vh coprab wcel rmgoursbound.8
      adantr adantr adantr wph cX cY cR cotp vz cv cre cfv vi cv vi cv vh cv
      caddc co cicc co wcel vz cv cim cfv vj cv vj cv vh cv caddc co cicc co
      wcel wa vz cc crab cA wss vt vi cv vi cv vh cv caddc co cicc co vt cv ci
      vj cv cmul co caddc co cF cfv citg vt vi cv vi cv vh cv caddc co cicc co
      vt cv ci vj cv vh cv caddc co cmul co caddc co cF cfv citg cmin co ci vt
      vj cv vj cv vh cv caddc co cicc co vi cv vh cv caddc co ci vt cv cmul co
      caddc co cF cfv citg vt vj cv vj cv vh cv caddc co cicc co vi cv ci vt
      cv cmul co caddc co cF cfv citg cmin co cmul co caddc co cabs cfv cT vh
      cv c2 cexp co cmul co cle wbr wn wa vi vj vh coprab wcel wa vx cv cr
      wcel vy cv cr wcel vr cv crp wcel w3a wa vx cv vy cv vr cv cotp vz cv
      cre cfv vi cv vi cv vh cv caddc co cicc co wcel vz cv cim cfv vj cv vj
      cv vh cv caddc co cicc co wcel wa vz cc crab cA wss vt vi cv vi cv vh cv
      caddc co cicc co vt cv ci vj cv cmul co caddc co cF cfv citg vt vi cv vi
      cv vh cv caddc co cicc co vt cv ci vj cv vh cv caddc co cmul co caddc co
      cF cfv citg cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi cv vh cv
      caddc co ci vt cv cmul co caddc co cF cfv citg vt vj cv vj cv vh cv
      caddc co cicc co vi cv ci vt cv cmul co caddc co cF cfv citg cmin co
      cmul co caddc co cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa vi
      vj vh coprab wcel simpr rmgoursdown ex rmgoursnest wph vx cv vy cv vr cv
      cotp vz cv cre cfv vi cv vi cv vh cv caddc co cicc co wcel vz cv cim cfv
      vj cv vj cv vh cv caddc co cicc co wcel wa vz cc crab cA wss vt vi cv vi
      cv vh cv caddc co cicc co vt cv ci vj cv cmul co caddc co cF cfv citg vt
      vi cv vi cv vh cv caddc co cicc co vt cv ci vj cv vh cv caddc co cmul co
      caddc co cF cfv citg cmin co ci vt vj cv vj cv vh cv caddc co cicc co vi
      cv vh cv caddc co ci vt cv cmul co caddc co cF cfv citg vt vj cv vj cv
      vh cv caddc co cicc co vi cv ci vt cv cmul co caddc co cF cfv citg cmin
      co cmul co caddc co cabs cfv cT vh cv c2 cexp co cmul co cle wbr wn wa
      vi vj vh coprab wcel vr cv ve cv clt wbr va cv vx cv vx cv vr cv caddc
      co cicc co wcel vb cv vy cv vy cv vr cv caddc co cicc co wcel wa w3a vr
      crp wrex vy cr wrex vx cr wrex ve crp wral vb cr wrex va cr wrex wn cX
      cY cR cotp vz cv cre cfv vi cv vi cv vh cv caddc co cicc co wcel vz cv
      cim cfv vj cv vj cv vh cv caddc co cicc co wcel wa vz cc crab cA wss vt
      vi cv vi cv vh cv caddc co cicc co vt cv ci vj cv cmul co caddc co cF
      cfv citg vt vi cv vi cv vh cv caddc co cicc co vt cv ci vj cv vh cv
      caddc co cmul co caddc co cF cfv citg cmin co ci vt vj cv vj cv vh cv
      caddc co cicc co vi cv vh cv caddc co ci vt cv cmul co caddc co cF cfv
      citg vt vj cv vj cv vh cv caddc co cicc co vi cv ci vt cv cmul co caddc
      co cF cfv citg cmin co cmul co caddc co cabs cfv cT vh cv c2 cexp co
      cmul co cle wbr wn wa vi vj vh coprab wcel wph vx vy vz vt cA cT ve vh
      vi vj cF vr va vb rmgoursbound.4 rmgoursbound.5 rmgoursbound.6
      rmgoursbound.8 rmgoursnone adantr pm2.65da rmgoursunless $.
$}

${
  $d u Z $.
  $d u R $.
  rmgourszero.1 $e |- ( ph -> Z e. CC ) $.
  rmgourszero.2 $e |- ( ph -> R e. RR+ ) $.
  rmgourszero.3 $e |- ( ph -> A. u e. RR+ ( abs ` Z ) <_ ( u x. ( R ^ 2 ) ) )
    $.
  $( A number with absolute value at most every positive multiple of a fixed
    positive area is zero. $)
  rmgourszero $p |- ( ph -> Z = 0 ) $=
    wph cZ cc0 wceq wph cZ cc0 wceq wn cZ cabs cfv cZ cabs cfv c2 cdiv co cR
      c2 cexp co cdiv co cR c2 cexp co cmul co cle wbr wph cZ cc0 wceq wn wa
      cZ cabs cfv vu cv cR c2 cexp co cmul co cle wbr cZ cabs cfv cZ cabs cfv
      c2 cdiv co cR c2 cexp co cdiv co cR c2 cexp co cmul co cle wbr vu crp cZ
      cabs cfv c2 cdiv co cR c2 cexp co cdiv co vu cv cZ cabs cfv c2 cdiv co
      cR c2 cexp co cdiv co wceq vu cv cR c2 cexp co cmul co cZ cabs cfv c2
      cdiv co cR c2 cexp co cdiv co cR c2 cexp co cmul co cZ cabs cfv cle vu
      cv cZ cabs cfv c2 cdiv co cR c2 cexp co cdiv co wceq vu cv cZ cabs cfv
      c2 cdiv co cR c2 cexp co cdiv co cR c2 cexp co cmul vu cv cZ cabs cfv c2
      cdiv co cR c2 cexp co cdiv co wceq id oveq1d breq2d wph cZ cabs cfv vu
      cv cR c2 cexp co cmul co cle wbr vu crp wral cZ cc0 wceq wn
      rmgourszero.3 adantr wph cZ cc0 wceq wn wa cR cZ wph cZ cc wcel cZ cc0
      wceq wn rmgourszero.1 adantr wph cR crp wcel cZ cc0 wceq wn
      rmgourszero.2 adantr wph cZ cc0 wceq wn wa cZ cc0 wph cZ cc0 wceq wn
      simpr neqned rmgourstol rspcdva wph cZ cc0 wceq wn wa cR cZ wph cZ cc
      wcel cZ cc0 wceq wn rmgourszero.1 adantr wph cR crp wcel cZ cc0 wceq wn
      rmgourszero.2 adantr wph cZ cc0 wceq wn wa cZ cc0 wph cZ cc0 wceq wn
      simpr neqned rmgoursfail pm2.65da notnotrd $.
$}

${
  $d t z u $.
  $d t A $.
  $d t F $.
  $d t X $.
  $d t Y $.
  $d t R $.
  $d z A $.
  $d z F $.
  $d z X $.
  $d z Y $.
  $d z R $.
  $d u A $.
  $d u F $.
  $d u X $.
  $d u Y $.
  $d u R $.
  $d u ph $.
  rmgoursall.1 $e |- ( ph -> X e. RR ) $.
  rmgoursall.2 $e |- ( ph -> Y e. RR ) $.
  rmgoursall.3 $e |- ( ph -> R e. RR+ ) $.
  rmgoursall.4 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmgoursall.5 $e |- ( ph -> F : A --> CC ) $.
  rmgoursall.6 $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmgoursall.7 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R ) )
    /\ ( Im ` z ) e. ( Y [,] ( Y + R ) ) ) } C_ A ) $.
  $( Quantify over the coefficient in the area estimate. $)
  rmgoursall $p |- ( ph -> A. u e. RR+ ( abs ` ( ( S. ( X [,] ( X + R ) ) ( F
    ` ( t + ( _i x. Y ) ) ) _d t - S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x.
    ( Y + R ) ) ) ) _d t ) + ( _i x. ( S. ( Y [,] ( Y + R ) ) ( F ` ( ( X + R
    ) + ( _i x. t ) ) ) _d t - S. ( Y [,] ( Y + R ) ) ( F ` ( X + ( _i x. t )
    ) ) _d t ) ) ) ) <_ ( u x. ( R ^ 2 ) ) ) $=
    wph vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg
      vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul co caddc co cF
      cfv citg cmin co ci vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv
      cmul co caddc co cF cfv citg vt cY cY cR caddc co cicc co cX ci vt cv
      cmul co caddc co cF cfv citg cmin co cmul co caddc co cabs cfv vu cv cR
      c2 cexp co cmul co cle wbr vu crp wph vu cv crp wcel wa vz vt cA cR vu
      cv cF cX cY wph cX cr wcel vu cv crp wcel rmgoursall.1 adantr wph cY cr
      wcel vu cv crp wcel rmgoursall.2 adantr wph cR crp wcel vu cv crp wcel
      rmgoursall.3 adantr wph cA ccnfld ctopn cfv wcel vu cv crp wcel
      rmgoursall.4 adantr wph cA cc cF wf vu cv crp wcel rmgoursall.5 adantr
      wph cA cc cF cdv co cdm wss vu cv crp wcel rmgoursall.6 adantr wph vz cv
      cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co
      cicc co wcel wa vz cc crab cA wss vu cv crp wcel rmgoursall.7 adantr wph
      vu cv crp wcel simpr rmgoursbound ralrimiva $.
$}

${
  $d t z u $.
  $d t A $.
  $d t F $.
  $d t X $.
  $d t Y $.
  $d t R $.
  $d z A $.
  $d z F $.
  $d z X $.
  $d z Y $.
  $d z R $.
  $d u A $.
  $d u F $.
  $d u X $.
  $d u Y $.
  $d u R $.
  rmgoursat.1 $e |- ( ph -> X e. RR ) $.
  rmgoursat.2 $e |- ( ph -> Y e. RR ) $.
  rmgoursat.3 $e |- ( ph -> R e. RR+ ) $.
  rmgoursat.4 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmgoursat.5 $e |- ( ph -> F : A --> CC ) $.
  rmgoursat.6 $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmgoursat.7 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R ) ) /\
    ( Im ` z ) e. ( Y [,] ( Y + R ) ) ) } C_ A ) $.
  $( Goursat theorem for a square. A holomorphic function on an open set has
    zero positively oriented circulation around every closed axis-parallel
    square contained there. $)
  rmgoursat $p |- ( ph -> ( ( S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. Y ) )
    ) _d t - S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. ( Y + R ) ) ) ) _d t )
    + ( _i x. ( S. ( Y [,] ( Y + R ) ) ( F ` ( ( X + R ) + ( _i x. t ) ) ) _d
    t - S. ( Y [,] ( Y + R ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) = 0 ) $=
    wph vu cR vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co cF cfv
      citg vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul co caddc
      co cF cfv citg cmin co ci vt cY cY cR caddc co cicc co cX cR caddc co ci
      vt cv cmul co caddc co cF cfv citg vt cY cY cR caddc co cicc co cX ci vt
      cv cmul co caddc co cF cfv citg cmin co cmul co caddc co wph vz vt cA cR
      cF cX cY rmgoursat.1 rmgoursat.2 rmgoursat.3 wph cA cc cF rmgoursat.5
      rmgoursat.6 rmancn rmgoursat.7 rmblcc rmgoursat.3 wph cX cr wcel cY cr
      wcel cR crp wcel w3a cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv
      co cdm wss w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim
      cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA wss w3a vt cX cX cR
      caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg vt cX cX cR
      caddc co cicc co vt cv ci cY cR caddc co cmul co caddc co cF cfv citg
      cmin co ci vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv cmul co
      caddc co cF cfv citg vt cY cY cR caddc co cicc co cX ci vt cv cmul co
      caddc co cF cfv citg cmin co cmul co caddc co cabs cfv vu cv cR c2 cexp
      co cmul co cle wbr vu crp wral wph cX cr wcel cY cr wcel cR crp wcel w3a
      cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a vz cv
      cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co
      cicc co wcel wa vz cc crab cA wss wph cX cr wcel cY cr wcel cR crp wcel
      rmgoursat.1 rmgoursat.2 rmgoursat.3 3jca wph cA ccnfld ctopn cfv wcel cA
      cc cF wf cA cc cF cdv co cdm wss rmgoursat.4 rmgoursat.5 rmgoursat.6
      3jca rmgoursat.7 3jca cX cr wcel cY cr wcel cR crp wcel w3a cA ccnfld
      ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a vz cv cre cfv cX
      cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel
      wa vz cc crab cA wss w3a vz vu vt cA cR cF cX cY cX cr wcel cY cr wcel
      cR crp wcel w3a cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm
      wss w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY
      cR caddc co cicc co wcel wa vz cc crab cA wss w3a cX cr wcel cY cr wcel
      cR crp wcel cX cr wcel cY cr wcel cR crp wcel w3a cA ccnfld ctopn cfv
      wcel cA cc cF wf cA cc cF cdv co cdm wss w3a vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab cA wss w3a cX cr wcel cY cr wcel cR crp wcel w3a cA ccnfld ctopn
      cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab cA wss cX cr wcel cY cr wcel cR crp wcel w3a cA ccnfld ctopn cfv
      wcel cA cc cF wf cA cc cF cdv co cdm wss w3a vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab cA wss w3a id simp1d simp1d cX cr wcel cY cr wcel cR crp wcel
      w3a cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a vz
      cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc
      co cicc co wcel wa vz cc crab cA wss w3a cX cr wcel cY cr wcel cR crp
      wcel cX cr wcel cY cr wcel cR crp wcel w3a cA ccnfld ctopn cfv wcel cA
      cc cF wf cA cc cF cdv co cdm wss w3a vz cv cre cfv cX cX cR caddc co
      cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab
      cA wss w3a cX cr wcel cY cr wcel cR crp wcel w3a cA ccnfld ctopn cfv
      wcel cA cc cF wf cA cc cF cdv co cdm wss w3a vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab cA wss cX cr wcel cY cr wcel cR crp wcel w3a cA ccnfld ctopn cfv
      wcel cA cc cF wf cA cc cF cdv co cdm wss w3a vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab cA wss w3a id simp1d simp2d cX cr wcel cY cr wcel cR crp wcel
      w3a cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a vz
      cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc
      co cicc co wcel wa vz cc crab cA wss w3a cX cr wcel cY cr wcel cR crp
      wcel cX cr wcel cY cr wcel cR crp wcel w3a cA ccnfld ctopn cfv wcel cA
      cc cF wf cA cc cF cdv co cdm wss w3a vz cv cre cfv cX cX cR caddc co
      cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab
      cA wss w3a cX cr wcel cY cr wcel cR crp wcel w3a cA ccnfld ctopn cfv
      wcel cA cc cF wf cA cc cF cdv co cdm wss w3a vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab cA wss cX cr wcel cY cr wcel cR crp wcel w3a cA ccnfld ctopn cfv
      wcel cA cc cF wf cA cc cF cdv co cdm wss w3a vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab cA wss w3a id simp1d simp3d cX cr wcel cY cr wcel cR crp wcel
      w3a cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a vz
      cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc
      co cicc co wcel wa vz cc crab cA wss w3a cA ccnfld ctopn cfv wcel cA cc
      cF wf cA cc cF cdv co cdm wss cX cr wcel cY cr wcel cR crp wcel w3a cA
      ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a vz cv cre
      cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc
      co wcel wa vz cc crab cA wss w3a cX cr wcel cY cr wcel cR crp wcel w3a
      cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a vz cv
      cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co
      cicc co wcel wa vz cc crab cA wss cX cr wcel cY cr wcel cR crp wcel w3a
      cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a vz cv
      cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co
      cicc co wcel wa vz cc crab cA wss w3a id simp2d simp1d cX cr wcel cY cr
      wcel cR crp wcel w3a cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv
      co cdm wss w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim
      cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA wss w3a cA ccnfld
      ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss cX cr wcel cY cr wcel
      cR crp wcel w3a cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm
      wss w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY
      cR caddc co cicc co wcel wa vz cc crab cA wss w3a cX cr wcel cY cr wcel
      cR crp wcel w3a cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm
      wss w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY
      cR caddc co cicc co wcel wa vz cc crab cA wss cX cr wcel cY cr wcel cR
      crp wcel w3a cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm
      wss w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY
      cR caddc co cicc co wcel wa vz cc crab cA wss w3a id simp2d simp2d cX cr
      wcel cY cr wcel cR crp wcel w3a cA ccnfld ctopn cfv wcel cA cc cF wf cA
      cc cF cdv co cdm wss w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz
      cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA wss w3a cA
      ccnfld ctopn cfv wcel cA cc cF wf cA cc cF cdv co cdm wss cX cr wcel cY
      cr wcel cR crp wcel w3a cA ccnfld ctopn cfv wcel cA cc cF wf cA cc cF
      cdv co cdm wss w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv
      cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA wss w3a cX cr
      wcel cY cr wcel cR crp wcel w3a cA ccnfld ctopn cfv wcel cA cc cF wf cA
      cc cF cdv co cdm wss w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz
      cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA wss cX cr
      wcel cY cr wcel cR crp wcel w3a cA ccnfld ctopn cfv wcel cA cc cF wf cA
      cc cF cdv co cdm wss w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz
      cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA wss w3a id
      simp2d simp3d cX cr wcel cY cr wcel cR crp wcel w3a cA ccnfld ctopn cfv
      wcel cA cc cF wf cA cc cF cdv co cdm wss w3a vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab cA wss w3a cX cr wcel cY cr wcel cR crp wcel w3a cA ccnfld ctopn
      cfv wcel cA cc cF wf cA cc cF cdv co cdm wss w3a vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab cA wss cX cr wcel cY cr wcel cR crp wcel w3a cA ccnfld ctopn cfv
      wcel cA cc cF wf cA cc cF cdv co cdm wss w3a vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab cA wss w3a id simp3d rmgoursall syl rmgourszero $.
$}

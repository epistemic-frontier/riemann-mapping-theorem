${
  $d z R $.
  $d t R $.
  $d t A $.
  $d t F $.
  $d t z $.
  $d z A $.
  $d z F $.
  rmblann.1 $e |- ( ph -> R e. RR+ ) $.
  rmblann.2 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( -u R [,] ( -u R + ( 2
    x. R ) ) ) /\ ( Im ` z ) e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ) } C_ A )
    $.
  rmblann.3 $e |- ( ph -> F e. ( ( A \ { 0 } ) -cn-> CC ) ) $.
  rmblann.4 $e |- ( ph -> ( A \ { 0 } ) C_ dom ( CC _D F ) ) $.
  $( The square annulus identity follows from Goursat on eight closed squares
    in the punctured domain. No continuity at the missing point is used. $)
  rmblann $p |- ( ph -> ( ( S. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( F ` ( t +
    ( _i x. -u R ) ) ) _d t - S. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( F ` ( t
    + ( _i x. ( -u R + ( 2 x. R ) ) ) ) ) _d t ) + ( _i x. ( S. ( -u R [,] (
    -u R + ( 2 x. R ) ) ) ( F ` ( ( -u R + ( 2 x. R ) ) + ( _i x. t ) ) ) _d t
    - S. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( F ` ( -u R + ( _i x. t ) ) ) _d
    t ) ) ) = ( ( S. ( -u ( R / 3 ) [,] ( -u ( R / 3 ) + ( 2 x. ( R / 3 ) ) )
    ) ( F ` ( t + ( _i x. -u ( R / 3 ) ) ) ) _d t - S. ( -u ( R / 3 ) [,] ( -u
    ( R / 3 ) + ( 2 x. ( R / 3 ) ) ) ) ( F ` ( t + ( _i x. ( -u ( R / 3 ) + (
    2 x. ( R / 3 ) ) ) ) ) ) _d t ) + ( _i x. ( S. ( -u ( R / 3 ) [,] ( -u ( R
    / 3 ) + ( 2 x. ( R / 3 ) ) ) ) ( F ` ( ( -u ( R / 3 ) + ( 2 x. ( R / 3 ) )
    ) + ( _i x. t ) ) ) _d t - S. ( -u ( R / 3 ) [,] ( -u ( R / 3 ) + ( 2 x. (
    R / 3 ) ) ) ) ( F ` ( -u ( R / 3 ) + ( _i x. t ) ) ) _d t ) ) ) ) $=
    wph vz vt cA cR cF rmblann.1 rmblann.2 rmblann.3 wph vz vt cA cc0 csn cdif
      c2 cR c3 cdiv co cmul co cF cR cneg cR cneg wph cR wph cR rmblann.1
      rpred renegcld wph cR wph cR rmblann.1 rpred renegcld wph c2 cR c3 cdiv
      co c2 crp wcel wph 2rp a1i wph cR c3 rmblann.1 c3 crp wcel wph 3rp a1i
      rpdivcld rpmulcld wph cA cc0 csn cdif cc cF wph cF cA cc0 csn cdif cc
      ccncf co wcel cA cc0 csn cdif cc cF wf rmblann.3 cA cc0 csn cdif cc cF
      cncff syl rmblann.4 rmanop wph cF cA cc0 csn cdif cc ccncf co wcel cA
      cc0 csn cdif cc cF wf rmblann.3 cA cc0 csn cdif cc cF cncff syl
      rmblann.4 wph vz cA cR rmblann.1 rmblann.2 rmrtann00 rmgoursat wph vz vt
      cA cc0 csn cdif c2 cR c3 cdiv co cmul co cF cR cneg c2 cR c3 cdiv co
      cmul co caddc co cR cneg wph cR cneg c2 cR c3 cdiv co cmul co wph cR wph
      cR rmblann.1 rpred renegcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3
      cdiv co c2 crp wcel wph 2rp a1i wph cR c3 rmblann.1 c3 crp wcel wph 3rp
      a1i rpdivcld rpmulcld rpred readdcld wph cR wph cR rmblann.1 rpred
      renegcld wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3
      rmblann.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld wph cA cc0 csn cdif
      cc cF wph cF cA cc0 csn cdif cc ccncf co wcel cA cc0 csn cdif cc cF wf
      rmblann.3 cA cc0 csn cdif cc cF cncff syl rmblann.4 rmanop wph cF cA cc0
      csn cdif cc ccncf co wcel cA cc0 csn cdif cc cF wf rmblann.3 cA cc0 csn
      cdif cc cF cncff syl rmblann.4 wph vz cA cR rmblann.1 rmblann.2
      rmrtann10 rmgoursat wph vz vt cA cc0 csn cdif c2 cR c3 cdiv co cmul co
      cF cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cR cneg wph cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co wph cR cneg c2 cR c3 cdiv co cmul co wph cR wph cR
      rmblann.1 rpred renegcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv
      co c2 crp wcel wph 2rp a1i wph cR c3 rmblann.1 c3 crp wcel wph 3rp a1i
      rpdivcld rpmulcld rpred readdcld wph c2 cR c3 cdiv co cmul co wph c2 cR
      c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3 rmblann.1 c3 crp wcel wph
      3rp a1i rpdivcld rpmulcld rpred readdcld wph cR wph cR rmblann.1 rpred
      renegcld wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3
      rmblann.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld wph cA cc0 csn cdif
      cc cF wph cF cA cc0 csn cdif cc ccncf co wcel cA cc0 csn cdif cc cF wf
      rmblann.3 cA cc0 csn cdif cc cF cncff syl rmblann.4 rmanop wph cF cA cc0
      csn cdif cc ccncf co wcel cA cc0 csn cdif cc cF wf rmblann.3 cA cc0 csn
      cdif cc cF cncff syl rmblann.4 wph vz cA cR rmblann.1 rmblann.2
      rmrtann20 rmgoursat wph vz vt cA cc0 csn cdif c2 cR c3 cdiv co cmul co
      cF cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co wph cR wph cR
      rmblann.1 rpred renegcld wph cR cneg c2 cR c3 cdiv co cmul co wph cR wph
      cR rmblann.1 rpred renegcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3
      cdiv co c2 crp wcel wph 2rp a1i wph cR c3 rmblann.1 c3 crp wcel wph 3rp
      a1i rpdivcld rpmulcld rpred readdcld wph c2 cR c3 cdiv co c2 crp wcel
      wph 2rp a1i wph cR c3 rmblann.1 c3 crp wcel wph 3rp a1i rpdivcld
      rpmulcld wph cA cc0 csn cdif cc cF wph cF cA cc0 csn cdif cc ccncf co
      wcel cA cc0 csn cdif cc cF wf rmblann.3 cA cc0 csn cdif cc cF cncff syl
      rmblann.4 rmanop wph cF cA cc0 csn cdif cc ccncf co wcel cA cc0 csn cdif
      cc cF wf rmblann.3 cA cc0 csn cdif cc cF cncff syl rmblann.4 wph vz cA
      cR rmblann.1 rmblann.2 rmrtann01 rmgoursat wph vz vt cA cc0 csn cdif c2
      cR c3 cdiv co cmul co cF cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co
      wph cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      wph cR cneg c2 cR c3 cdiv co cmul co wph cR wph cR rmblann.1 rpred
      renegcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel
      wph 2rp a1i wph cR c3 rmblann.1 c3 crp wcel wph 3rp a1i rpdivcld
      rpmulcld rpred readdcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv
      co c2 crp wcel wph 2rp a1i wph cR c3 rmblann.1 c3 crp wcel wph 3rp a1i
      rpdivcld rpmulcld rpred readdcld wph cR cneg c2 cR c3 cdiv co cmul co
      wph cR wph cR rmblann.1 rpred renegcld wph c2 cR c3 cdiv co cmul co wph
      c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3 rmblann.1 c3 crp wcel
      wph 3rp a1i rpdivcld rpmulcld rpred readdcld wph c2 cR c3 cdiv co c2 crp
      wcel wph 2rp a1i wph cR c3 rmblann.1 c3 crp wcel wph 3rp a1i rpdivcld
      rpmulcld wph cA cc0 csn cdif cc cF wph cF cA cc0 csn cdif cc ccncf co
      wcel cA cc0 csn cdif cc cF wf rmblann.3 cA cc0 csn cdif cc cF cncff syl
      rmblann.4 rmanop wph cF cA cc0 csn cdif cc ccncf co wcel cA cc0 csn cdif
      cc cF wf rmblann.3 cA cc0 csn cdif cc cF cncff syl rmblann.4 wph vz cA
      cR rmblann.1 rmblann.2 rmrtann21 rmgoursat wph vz vt cA cc0 csn cdif c2
      cR c3 cdiv co cmul co cF cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co wph cR wph cR rmblann.1 rpred
      renegcld wph cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co wph cR cneg c2 cR c3 cdiv co cmul co wph cR wph cR rmblann.1
      rpred renegcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp
      wcel wph 2rp a1i wph cR c3 rmblann.1 c3 crp wcel wph 3rp a1i rpdivcld
      rpmulcld rpred readdcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv
      co c2 crp wcel wph 2rp a1i wph cR c3 rmblann.1 c3 crp wcel wph 3rp a1i
      rpdivcld rpmulcld rpred readdcld wph c2 cR c3 cdiv co c2 crp wcel wph
      2rp a1i wph cR c3 rmblann.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld
      wph cA cc0 csn cdif cc cF wph cF cA cc0 csn cdif cc ccncf co wcel cA cc0
      csn cdif cc cF wf rmblann.3 cA cc0 csn cdif cc cF cncff syl rmblann.4
      rmanop wph cF cA cc0 csn cdif cc ccncf co wcel cA cc0 csn cdif cc cF wf
      rmblann.3 cA cc0 csn cdif cc cF cncff syl rmblann.4 wph vz cA cR
      rmblann.1 rmblann.2 rmrtann02 rmgoursat wph vz vt cA cc0 csn cdif c2 cR
      c3 cdiv co cmul co cF cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co wph
      cR cneg c2 cR c3 cdiv co cmul co wph cR wph cR rmblann.1 rpred renegcld
      wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp
      a1i wph cR c3 rmblann.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld rpred
      readdcld wph cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co wph cR cneg c2 cR c3 cdiv co cmul co wph cR wph cR rmblann.1
      rpred renegcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp
      wcel wph 2rp a1i wph cR c3 rmblann.1 c3 crp wcel wph 3rp a1i rpdivcld
      rpmulcld rpred readdcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv
      co c2 crp wcel wph 2rp a1i wph cR c3 rmblann.1 c3 crp wcel wph 3rp a1i
      rpdivcld rpmulcld rpred readdcld wph c2 cR c3 cdiv co c2 crp wcel wph
      2rp a1i wph cR c3 rmblann.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld
      wph cA cc0 csn cdif cc cF wph cF cA cc0 csn cdif cc ccncf co wcel cA cc0
      csn cdif cc cF wf rmblann.3 cA cc0 csn cdif cc cF cncff syl rmblann.4
      rmanop wph cF cA cc0 csn cdif cc ccncf co wcel cA cc0 csn cdif cc cF wf
      rmblann.3 cA cc0 csn cdif cc cF cncff syl rmblann.4 wph vz cA cR
      rmblann.1 rmblann.2 rmrtann12 rmgoursat wph vz vt cA cc0 csn cdif c2 cR
      c3 cdiv co cmul co cF cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co wph cR cneg c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co wph cR cneg c2 cR c3 cdiv co cmul co wph cR
      wph cR rmblann.1 rpred renegcld wph c2 cR c3 cdiv co cmul co wph c2 cR
      c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3 rmblann.1 c3 crp wcel wph
      3rp a1i rpdivcld rpmulcld rpred readdcld wph c2 cR c3 cdiv co cmul co
      wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3 rmblann.1 c3 crp
      wcel wph 3rp a1i rpdivcld rpmulcld rpred readdcld wph cR cneg c2 cR c3
      cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co wph cR cneg c2 cR c3
      cdiv co cmul co wph cR wph cR rmblann.1 rpred renegcld wph c2 cR c3 cdiv
      co cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3
      rmblann.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld rpred readdcld wph
      c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i
      wph cR c3 rmblann.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld rpred
      readdcld wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3
      rmblann.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld wph cA cc0 csn cdif
      cc cF wph cF cA cc0 csn cdif cc ccncf co wcel cA cc0 csn cdif cc cF wf
      rmblann.3 cA cc0 csn cdif cc cF cncff syl rmblann.4 rmanop wph cF cA cc0
      csn cdif cc ccncf co wcel cA cc0 csn cdif cc cF wf rmblann.3 cA cc0 csn
      cdif cc cF cncff syl rmblann.4 wph vz cA cR rmblann.1 rmblann.2
      rmrtann22 rmgoursat rmblstep $.
$}

${
  $d t F $.
  $d t r $.
  $d r F $.
  $d t z $.
  $d r z $.
  $d z F $.
  rmblannall.1 $e |- ( ph -> F : ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    --> CC ) $.
  rmblannall.2 $e |- ( ph -> ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) C_
    dom ( CC _D F ) ) $.
  rmblannall.3 $e |- ( ph -> F e. ( ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 }
    ) -cn-> CC ) ) $.
  $( Every square of radius at most one half lies in the unit disk. For a
    holomorphic function on the punctured disk its boundary integral is
    unchanged by reduction of the radius to one third. $)
  rmblannall $p |- ( ph -> A. r e. RR+ ( r <_ ( 1 / 2 ) -> ( ( S. ( -u r [,] (
    -u r + ( 2 x. r ) ) ) ( F ` ( t + ( _i x. -u r ) ) ) _d t - S. ( -u r [,]
    ( -u r + ( 2 x. r ) ) ) ( F ` ( t + ( _i x. ( -u r + ( 2 x. r ) ) ) ) ) _d
    t ) + ( _i x. ( S. ( -u r [,] ( -u r + ( 2 x. r ) ) ) ( F ` ( ( -u r + ( 2
    x. r ) ) + ( _i x. t ) ) ) _d t - S. ( -u r [,] ( -u r + ( 2 x. r ) ) ) (
    F ` ( -u r + ( _i x. t ) ) ) _d t ) ) ) = ( ( S. ( -u ( r / 3 ) [,] ( -u (
    r / 3 ) + ( 2 x. ( r / 3 ) ) ) ) ( F ` ( t + ( _i x. -u ( r / 3 ) ) ) ) _d
    t - S. ( -u ( r / 3 ) [,] ( -u ( r / 3 ) + ( 2 x. ( r / 3 ) ) ) ) ( F ` (
    t + ( _i x. ( -u ( r / 3 ) + ( 2 x. ( r / 3 ) ) ) ) ) ) _d t ) + ( _i x. (
    S. ( -u ( r / 3 ) [,] ( -u ( r / 3 ) + ( 2 x. ( r / 3 ) ) ) ) ( F ` ( ( -u
    ( r / 3 ) + ( 2 x. ( r / 3 ) ) ) + ( _i x. t ) ) ) _d t - S. ( -u ( r / 3
    ) [,] ( -u ( r / 3 ) + ( 2 x. ( r / 3 ) ) ) ) ( F ` ( -u ( r / 3 ) + ( _i
    x. t ) ) ) _d t ) ) ) ) ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cF wf cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif cc cF cdv co cdm wss cF cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif cc ccncf co wcel w3a vr cv c1 c2 cdiv
      co cle wbr vt vr cv cneg vr cv cneg c2 vr cv cmul co caddc co cicc co vt
      cv ci vr cv cneg cmul co caddc co cF cfv citg vt vr cv cneg vr cv cneg
      c2 vr cv cmul co caddc co cicc co vt cv ci vr cv cneg c2 vr cv cmul co
      caddc co cmul co caddc co cF cfv citg cmin co ci vt vr cv cneg vr cv
      cneg c2 vr cv cmul co caddc co cicc co vr cv cneg c2 vr cv cmul co caddc
      co ci vt cv cmul co caddc co cF cfv citg vt vr cv cneg vr cv cneg c2 vr
      cv cmul co caddc co cicc co vr cv cneg ci vt cv cmul co caddc co cF cfv
      citg cmin co cmul co caddc co vt vr cv c3 cdiv co cneg vr cv c3 cdiv co
      cneg c2 vr cv c3 cdiv co cmul co caddc co cicc co vt cv ci vr cv c3 cdiv
      co cneg cmul co caddc co cF cfv citg vt vr cv c3 cdiv co cneg vr cv c3
      cdiv co cneg c2 vr cv c3 cdiv co cmul co caddc co cicc co vt cv ci vr cv
      c3 cdiv co cneg c2 vr cv c3 cdiv co cmul co caddc co cmul co caddc co cF
      cfv citg cmin co ci vt vr cv c3 cdiv co cneg vr cv c3 cdiv co cneg c2 vr
      cv c3 cdiv co cmul co caddc co cicc co vr cv c3 cdiv co cneg c2 vr cv c3
      cdiv co cmul co caddc co ci vt cv cmul co caddc co cF cfv citg vt vr cv
      c3 cdiv co cneg vr cv c3 cdiv co cneg c2 vr cv c3 cdiv co cmul co caddc
      co cicc co vr cv c3 cdiv co cneg ci vt cv cmul co caddc co cF cfv citg
      cmin co cmul co caddc co wceq wi vr crp wral wph cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif cc cF cdv co cdm wss cF cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif cc ccncf co wcel rmblannall.1 rmblannall.2 rmblannall.3 3jca
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cF wf cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif cc cF cdv co cdm wss cF cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif cc ccncf co wcel w3a vr cv c1 c2 cdiv co
      cle wbr vt vr cv cneg vr cv cneg c2 vr cv cmul co caddc co cicc co vt cv
      ci vr cv cneg cmul co caddc co cF cfv citg vt vr cv cneg vr cv cneg c2
      vr cv cmul co caddc co cicc co vt cv ci vr cv cneg c2 vr cv cmul co
      caddc co cmul co caddc co cF cfv citg cmin co ci vt vr cv cneg vr cv
      cneg c2 vr cv cmul co caddc co cicc co vr cv cneg c2 vr cv cmul co caddc
      co ci vt cv cmul co caddc co cF cfv citg vt vr cv cneg vr cv cneg c2 vr
      cv cmul co caddc co cicc co vr cv cneg ci vt cv cmul co caddc co cF cfv
      citg cmin co cmul co caddc co vt vr cv c3 cdiv co cneg vr cv c3 cdiv co
      cneg c2 vr cv c3 cdiv co cmul co caddc co cicc co vt cv ci vr cv c3 cdiv
      co cneg cmul co caddc co cF cfv citg vt vr cv c3 cdiv co cneg vr cv c3
      cdiv co cneg c2 vr cv c3 cdiv co cmul co caddc co cicc co vt cv ci vr cv
      c3 cdiv co cneg c2 vr cv c3 cdiv co cmul co caddc co cmul co caddc co cF
      cfv citg cmin co ci vt vr cv c3 cdiv co cneg vr cv c3 cdiv co cneg c2 vr
      cv c3 cdiv co cmul co caddc co cicc co vr cv c3 cdiv co cneg c2 vr cv c3
      cdiv co cmul co caddc co ci vt cv cmul co caddc co cF cfv citg vt vr cv
      c3 cdiv co cneg vr cv c3 cdiv co cneg c2 vr cv c3 cdiv co cmul co caddc
      co cicc co vr cv c3 cdiv co cneg ci vt cv cmul co caddc co cF cfv citg
      cmin co cmul co caddc co wceq wi vr crp cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc
      cF cdv co cdm wss cF cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc
      ccncf co wcel w3a vr cv crp wcel wa vr cv c1 c2 cdiv co cle wbr vt vr cv
      cneg vr cv cneg c2 vr cv cmul co caddc co cicc co vt cv ci vr cv cneg
      cmul co caddc co cF cfv citg vt vr cv cneg vr cv cneg c2 vr cv cmul co
      caddc co cicc co vt cv ci vr cv cneg c2 vr cv cmul co caddc co cmul co
      caddc co cF cfv citg cmin co ci vt vr cv cneg vr cv cneg c2 vr cv cmul
      co caddc co cicc co vr cv cneg c2 vr cv cmul co caddc co ci vt cv cmul
      co caddc co cF cfv citg vt vr cv cneg vr cv cneg c2 vr cv cmul co caddc
      co cicc co vr cv cneg ci vt cv cmul co caddc co cF cfv citg cmin co cmul
      co caddc co vt vr cv c3 cdiv co cneg vr cv c3 cdiv co cneg c2 vr cv c3
      cdiv co cmul co caddc co cicc co vt cv ci vr cv c3 cdiv co cneg cmul co
      caddc co cF cfv citg vt vr cv c3 cdiv co cneg vr cv c3 cdiv co cneg c2
      vr cv c3 cdiv co cmul co caddc co cicc co vt cv ci vr cv c3 cdiv co cneg
      c2 vr cv c3 cdiv co cmul co caddc co cmul co caddc co cF cfv citg cmin
      co ci vt vr cv c3 cdiv co cneg vr cv c3 cdiv co cneg c2 vr cv c3 cdiv co
      cmul co caddc co cicc co vr cv c3 cdiv co cneg c2 vr cv c3 cdiv co cmul
      co caddc co ci vt cv cmul co caddc co cF cfv citg vt vr cv c3 cdiv co
      cneg vr cv c3 cdiv co cneg c2 vr cv c3 cdiv co cmul co caddc co cicc co
      vr cv c3 cdiv co cneg ci vt cv cmul co caddc co cF cfv citg cmin co cmul
      co caddc co wceq cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cF wf
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cF cdv co cdm wss cF
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc ccncf co wcel w3a vr cv
      crp wcel wa vr cv c1 c2 cdiv co cle wbr wa vz vt cc0 c1 cabs cmin ccom
      cbl cfv co vr cv cF cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cF
      wf cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cF cdv co cdm wss cF
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc ccncf co wcel w3a vr cv
      crp wcel wa vr cv crp wcel vr cv c1 c2 cdiv co cle wbr cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif cc cF wf cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif cc cF cdv co cdm wss cF cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif cc ccncf co wcel w3a vr cv crp wcel simpr adantr cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif cc cF wf cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif cc cF cdv co cdm wss cF cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif cc ccncf co wcel w3a vr cv crp wcel wa vr cv c1
      c2 cdiv co cle wbr wa vz vr cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cF cdv co
      cdm wss cF cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc ccncf co
      wcel w3a vr cv crp wcel wa vr cv crp wcel vr cv c1 c2 cdiv co cle wbr
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cF wf cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif cc cF cdv co cdm wss cF cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif cc ccncf co wcel w3a vr cv crp wcel simpr
      adantr cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cF wf cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif cc cF cdv co cdm wss cF cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif cc ccncf co wcel w3a vr cv crp
      wcel wa vr cv c1 c2 cdiv co cle wbr simpr rmrtsqunitd cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif cc cF wf cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif cc cF cdv co cdm wss cF cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif cc ccncf co wcel w3a vr cv crp wcel wa cF cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif cc ccncf co wcel vr cv c1 c2 cdiv co cle
      wbr cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cF wf cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif cc cF cdv co cdm wss cF cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif cc ccncf co wcel w3a cF cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif cc ccncf co wcel vr cv crp wcel cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif cc cF wf cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif cc cF cdv co cdm wss cF cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif cc ccncf co wcel simp3 adantr adantr cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif cc cF wf cc0 c1 cabs cmin ccom cbl cfv
      co cc0 csn cdif cc cF cdv co cdm wss cF cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif cc ccncf co wcel w3a vr cv crp wcel wa cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif cc cF cdv co cdm wss vr cv c1 c2 cdiv co
      cle wbr cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cF wf cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif cc cF cdv co cdm wss cF cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif cc ccncf co wcel w3a cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif cc cF cdv co cdm wss vr cv crp wcel
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cF wf cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif cc cF cdv co cdm wss cF cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif cc ccncf co wcel simp2 adantr adantr
      rmblann ex ralrimiva syl $.
$}

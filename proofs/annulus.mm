${
  rmrtcenter.1 $e |- ( ph -> R e. RR+ ) $.
  $( Right endpoint of a symmetric interval of length twice its radius. $)
  rmrtcenter $p |- ( ph -> ( -u R + ( 2 x. R ) ) = R ) $=
    wph cR cneg c2 cR cmul co caddc co c2 cR cmul co cR cneg caddc co c2 cR
      cmul co cR cmin co cR wph cR cneg c2 cR cmul co wph cR wph cR wph cR
      rmrtcenter.1 rpred recnd negcld wph c2 cR cmul co wph c2 cR cmul co wph
      c2 cR c2 crp wcel wph 2rp a1i rmrtcenter.1 rpmulcld rpred recnd addcomd
      wph c2 cR cmul co cR wph c2 cR cmul co wph c2 cR cmul co wph c2 cR c2
      crp wcel wph 2rp a1i rmrtcenter.1 rpmulcld rpred recnd wph cR wph cR
      rmrtcenter.1 rpred recnd negsubd wph c2 cR cmul co cR cmin co cR wceq cR
      cR caddc co c2 cR cmul co wceq wph c2 cR cmul co cR cR caddc co wph cR
      wph cR wph cR rmrtcenter.1 rpred recnd 2timesd eqcomd wph c2 cR cmul co
      cR cR wph c2 cR cmul co wph c2 cR cmul co wph c2 cR c2 crp wcel wph 2rp
      a1i rmrtcenter.1 rpmulcld rpred recnd wph cR wph cR rmrtcenter.1 rpred
      recnd wph cR wph cR rmrtcenter.1 rpred recnd subaddd mpbird 3eqtrd $.
  $( Rewrite a symmetric interval by its endpoints. $)
  rmrtcenterint $p |- ( ph -> ( -u R [,] ( -u R + ( 2 x. R ) ) ) = ( -u R [,]
    R ) ) $=
    wph cR cneg c2 cR cmul co caddc co cR cR cneg cicc wph cR rmrtcenter.1
      rmrtcenter oveq2d $.
$}

${
  rmrtthree.1 $e |- ( ph -> A e. CC ) $.
  $( Twice a number plus the number is three times the number. $)
  rmrtthree $p |- ( ph -> ( ( 2 x. A ) + A ) = ( 3 x. A ) ) $=
    wph c3 cA cmul co c2 c1 caddc co cA cmul co c2 cA cmul co c1 cA cmul co
      caddc co c2 cA cmul co cA caddc co wph c2 c1 caddc co cA cmul co c3 cA
      cmul co wph c2 c1 caddc co c3 cA cmul c2 c1 caddc co c3 wceq wph 2p1e3
      a1i oveq1d eqcomd wph c2 c1 cA wph 2cnd wph 1cnd rmrtthree.1 adddird wph
      c1 cA cmul co cA c2 cA cmul co caddc wph cA rmrtthree.1 mullidd oveq2d
      3eqtrrd $.
$}

${
  rmrtannnum.1 $e |- ( ph -> R e. RR+ ) $.
  $( Two thirds of the radius plus one third recover the radius. $)
  rmrtannsum $p |- ( ph -> ( ( 2 x. ( R / 3 ) ) + ( R / 3 ) ) = R ) $=
    wph c2 cR c3 cdiv co cmul co cR c3 cdiv co caddc co c3 cR c3 cdiv co cmul
      co cR wph cR c3 cdiv co wph cR c3 cdiv co wph cR c3 cdiv co wph cR c3
      rmrtannnum.1 c3 crp wcel wph 3rp a1i rpdivcld rpred recnd rmrtthree wph
      cR c3 wph cR wph cR rmrtannnum.1 rpred recnd c3 cc wcel wph 3cn a1i c3
      cc0 wne wph 3ne0 a1i divcan2d eqtrd $.
  $( The first interior dividing line is at minus one third of the radius. $)
  rmrtannx $p |- ( ph -> ( -u R + ( 2 x. ( R / 3 ) ) ) = -u ( R / 3 ) ) $=
    wph cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co cR
      cneg caddc co c2 cR c3 cdiv co cmul co cR cmin co cR c3 cdiv co cneg wph
      cR cneg c2 cR c3 cdiv co cmul co wph cR wph cR wph cR rmrtannnum.1 rpred
      recnd negcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co cmul co
      wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3 rmrtannnum.1 c3
      crp wcel wph 3rp a1i rpdivcld rpmulcld rpred recnd addcomd wph c2 cR c3
      cdiv co cmul co cR wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co
      cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3
      rmrtannnum.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld rpred recnd wph
      cR wph cR rmrtannnum.1 rpred recnd negsubd wph cR c2 cR c3 cdiv co cmul
      co cmin co cneg c2 cR c3 cdiv co cmul co cR cmin co cR c3 cdiv co cneg
      wph cR c2 cR c3 cdiv co cmul co wph cR wph cR rmrtannnum.1 rpred recnd
      wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co cmul co wph c2 cR c3
      cdiv co c2 crp wcel wph 2rp a1i wph cR c3 rmrtannnum.1 c3 crp wcel wph
      3rp a1i rpdivcld rpmulcld rpred recnd negsubdi2d wph cR c2 cR c3 cdiv co
      cmul co cmin co cR c3 cdiv co wph cR c2 cR c3 cdiv co cmul co cmin co cR
      c3 cdiv co wceq c2 cR c3 cdiv co cmul co cR c3 cdiv co caddc co cR wceq
      wph cR rmrtannnum.1 rmrtannsum wph cR c2 cR c3 cdiv co cmul co cR c3
      cdiv co wph cR wph cR rmrtannnum.1 rpred recnd wph c2 cR c3 cdiv co cmul
      co wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp
      a1i wph cR c3 rmrtannnum.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld
      rpred recnd wph cR c3 cdiv co wph cR c3 cdiv co wph cR c3 rmrtannnum.1
      c3 crp wcel wph 3rp a1i rpdivcld rpred recnd subaddd mpbird negeqd
      eqtr3d 3eqtrd $.
  $( The second interior dividing line is at one third of the radius. $)
  rmrtanny $p |- ( ph -> ( ( -u R + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) )
    ) = ( R / 3 ) ) $=
    wph cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cR c3 cdiv co cneg c2 cR c3 cdiv co cmul co caddc co cR c3 cdiv
      co wph cR cneg c2 cR c3 cdiv co cmul co caddc co cR c3 cdiv co cneg c2
      cR c3 cdiv co cmul co caddc wph cR rmrtannnum.1 rmrtannx oveq1d wph cR
      c3 cdiv co wph cR c3 rmrtannnum.1 c3 crp wcel wph 3rp a1i rpdivcld
      rmrtcenter eqtrd $.
  $( The third step reaches the right endpoint. $)
  rmrtannz $p |- ( ph -> ( ( ( -u R + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 )
    ) ) + ( 2 x. ( R / 3 ) ) ) = R ) $=
    wph cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cR c3 cdiv co c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co cR c3 cdiv co caddc co cR
      wph cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cR c3 cdiv co c2 cR c3 cdiv co cmul co caddc wph cR
      rmrtannnum.1 rmrtanny oveq1d wph cR c3 cdiv co c2 cR c3 cdiv co cmul co
      wph cR c3 cdiv co wph cR c3 cdiv co wph cR c3 rmrtannnum.1 c3 crp wcel
      wph 3rp a1i rpdivcld rpred recnd wph c2 cR c3 cdiv co cmul co wph c2 cR
      c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR
      c3 rmrtannnum.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld rpred recnd
      addcomd wph cR rmrtannnum.1 rmrtannsum 3eqtrd $.
  $( Three congruent tile widths make the full side length. $)
  rmrtannh $p |- ( ph -> ( ( ( 2 x. ( R / 3 ) ) + ( 2 x. ( R / 3 ) ) ) + ( 2
    x. ( R / 3 ) ) ) = ( 2 x. R ) ) $=
    wph c2 cR c3 cdiv co cmul co c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co c2 c2 cR c3 cdiv co cmul co cmul co c2 cR c3
      cdiv co cmul co caddc co c2 c2 cR c3 cdiv co cmul co cR c3 cdiv co caddc
      co cmul co c2 cR cmul co wph c2 c2 cR c3 cdiv co cmul co cmul co c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co wph c2 c2 cR c3 cdiv
      co cmul co cmul co c2 cR c3 cdiv co cmul co c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc wph c2 cR c3 cdiv co cmul co wph
      c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv
      co c2 crp wcel wph 2rp a1i wph cR c3 rmrtannnum.1 c3 crp wcel wph 3rp
      a1i rpdivcld rpmulcld rpred recnd 2timesd oveq1d eqcomd wph c2 c2 cR c3
      cdiv co cmul co cR c3 cdiv co caddc co cmul co c2 c2 cR c3 cdiv co cmul
      co cmul co c2 cR c3 cdiv co cmul co caddc co wph c2 c2 cR c3 cdiv co
      cmul co cR c3 cdiv co wph 2cnd wph c2 cR c3 cdiv co cmul co wph c2 cR c3
      cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3
      rmrtannnum.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld rpred recnd wph
      cR c3 cdiv co wph cR c3 cdiv co wph cR c3 rmrtannnum.1 c3 crp wcel wph
      3rp a1i rpdivcld rpred recnd adddid eqcomd wph c2 cR c3 cdiv co cmul co
      cR c3 cdiv co caddc co cR c2 cmul wph cR rmrtannnum.1 rmrtannsum oveq2d
      3eqtrd $.
$}

${
  rmrtannint.1 $e |- ( ph -> R e. RR+ ) $.
  $( The first subinterval is contained in the full interval. $)
  rmrtannint0 $p |- ( ph -> ( -u R [,] ( -u R + ( 2 x. ( R / 3 ) ) ) ) C_ ( -u
    R [,] ( -u R + ( 2 x. R ) ) ) ) $=
    wph cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co cR cneg cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co cicc co cR cneg cR cneg c2 cR cmul co
      caddc co cicc co wph cR cneg cr wcel cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cr wcel wa cR cneg cR cneg cle wbr cR cneg c2 cR c3 cdiv co
      cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cle wbr wa cR cneg
      cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co cR cneg cR cneg c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co cicc co wss wph cR cneg cr wcel cR cneg c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co cr wcel wph cR wph cR rmrtannint.1 rpred
      renegcld wph cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co wph cR cneg c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co wph cR cneg c2 cR c3 cdiv co
      cmul co wph cR wph cR rmrtannint.1 rpred renegcld wph c2 cR c3 cdiv co
      cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3
      rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld rpred readdcld
      wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp
      a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld
      rpred readdcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp
      wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld
      rpmulcld rpred readdcld jca wph cR cneg cR cneg cle wbr cR cneg c2 cR c3
      cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cle wbr
      wph cR cneg wph cR wph cR rmrtannint.1 rpred renegcld leidd wph cR cneg
      c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co wph cR cneg c2 cR c3 cdiv co cmul co wph cR wph cR rmrtannint.1
      rpred renegcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp
      wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld
      rpmulcld rpred readdcld wph cR cneg c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co wph cR cneg c2 cR c3 cdiv co cmul co wph cR wph cR
      rmrtannint.1 rpred renegcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3
      cdiv co c2 crp wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph
      3rp a1i rpdivcld rpmulcld rpred readdcld wph c2 cR c3 cdiv co cmul co
      wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3
      crp wcel wph 3rp a1i rpdivcld rpmulcld rpred readdcld wph cR cneg c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co wph cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co wph cR cneg c2 cR c3 cdiv co cmul co wph cR wph cR
      rmrtannint.1 rpred renegcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3
      cdiv co c2 crp wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph
      3rp a1i rpdivcld rpmulcld rpred readdcld wph c2 cR c3 cdiv co cmul co
      wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3
      crp wcel wph 3rp a1i rpdivcld rpmulcld rpred readdcld wph c2 cR c3 cdiv
      co cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3
      rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld rpred readdcld
      wph cc0 c2 cR c3 cdiv co cmul co cle wbr cR cneg c2 cR c3 cdiv co cmul
      co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cle wbr wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv
      co c2 crp wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp
      a1i rpdivcld rpmulcld rpge0d wph cR cneg c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co wph cR cneg c2 cR c3 cdiv co cmul co wph cR
      wph cR rmrtannint.1 rpred renegcld wph c2 cR c3 cdiv co cmul co wph c2
      cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel
      wph 3rp a1i rpdivcld rpmulcld rpred readdcld wph c2 cR c3 cdiv co cmul
      co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3 rmrtannint.1
      c3 crp wcel wph 3rp a1i rpdivcld rpmulcld rpred addge01d mpbid wph cc0
      c2 cR c3 cdiv co cmul co cle wbr cR cneg c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cle wbr wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2
      crp wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i
      rpdivcld rpmulcld rpge0d wph cR cneg c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co wph cR cneg
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co wph cR cneg
      c2 cR c3 cdiv co cmul co wph cR wph cR rmrtannint.1 rpred renegcld wph
      c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i
      wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld rpred
      readdcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel
      wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld
      rpmulcld rpred readdcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv
      co c2 crp wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp
      a1i rpdivcld rpmulcld rpred addge01d mpbid letrd jca cR cneg cR cneg c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co cR cneg cR cneg c2 cR c3 cdiv co cmul co
      caddc co iccss syl2anc wph cR cneg c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg
      c2 cR cmul co caddc co cR cneg cicc wph cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cR cR cneg c2 cR cmul co caddc co wph cR rmrtannint.1 rmrtannz
      wph cR rmrtannint.1 rmrtcenter eqtr4d oveq2d sseqtrd $.
  $( The second subinterval is contained in the full interval. $)
  rmrtannint1 $p |- ( ph -> ( ( -u R + ( 2 x. ( R / 3 ) ) ) [,] ( ( -u R + ( 2
    x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) ) C_ ( -u R [,] ( -u R + ( 2 x. R
    ) ) ) ) $=
    wph cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co cR cneg cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co cicc co cR cneg cR cneg c2 cR cmul co
      caddc co cicc co wph cR cneg cr wcel cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cr wcel wa cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co
      cle wbr cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cle wbr wa cR cneg c2
      cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co cicc co cR cneg cR cneg c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cicc co wss wph cR cneg cr wcel cR cneg c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cr wcel wph cR wph cR rmrtannint.1 rpred renegcld wph
      cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co wph cR cneg c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co wph cR cneg c2 cR c3 cdiv co cmul co wph cR
      wph cR rmrtannint.1 rpred renegcld wph c2 cR c3 cdiv co cmul co wph c2
      cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel
      wph 3rp a1i rpdivcld rpmulcld rpred readdcld wph c2 cR c3 cdiv co cmul
      co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3 rmrtannint.1
      c3 crp wcel wph 3rp a1i rpdivcld rpmulcld rpred readdcld wph c2 cR c3
      cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3
      rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld rpred readdcld
      jca wph cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cle wbr cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co cle wbr wph cc0 c2 cR c3 cdiv co
      cmul co cle wbr cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cle
      wbr wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel wph
      2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld
      rpge0d wph cR cneg c2 cR c3 cdiv co cmul co wph cR wph cR rmrtannint.1
      rpred renegcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp
      wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld
      rpmulcld rpred addge01d mpbid wph cc0 c2 cR c3 cdiv co cmul co cle wbr
      cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc
      co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cle wbr wph c2 cR c3 cdiv co
      cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3
      rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld rpge0d wph cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co wph cR cneg c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co wph cR cneg c2 cR c3 cdiv co cmul co wph cR wph
      cR rmrtannint.1 rpred renegcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3
      cdiv co c2 crp wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph
      3rp a1i rpdivcld rpmulcld rpred readdcld wph c2 cR c3 cdiv co cmul co
      wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3
      crp wcel wph 3rp a1i rpdivcld rpmulcld rpred readdcld wph c2 cR c3 cdiv
      co cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3
      rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld rpred addge01d
      mpbid jca cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR
      c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co caddc co iccss syl2anc wph cR cneg c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cR cneg c2 cR cmul co caddc co cR cneg cicc wph cR cneg
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co caddc co cR cR cneg c2 cR cmul co caddc co wph cR
      rmrtannint.1 rmrtannz wph cR rmrtannint.1 rmrtcenter eqtr4d oveq2d
      sseqtrd $.
  $( The third subinterval is contained in the full interval. $)
  rmrtannint2 $p |- ( ph -> ( ( ( -u R + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3
    ) ) ) [,] ( ( ( -u R + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) + ( 2
    x. ( R / 3 ) ) ) ) C_ ( -u R [,] ( -u R + ( 2 x. R ) ) ) ) $=
    wph cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co cR cneg cR cneg c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co cicc co cR cneg cR cneg c2 cR cmul co caddc
      co cicc co wph cR cneg cr wcel cR cneg c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cr
      wcel wa cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co cle wbr cR cneg c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co caddc co cle wbr wa cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co cicc co cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wss wph cR cneg cr wcel cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cr wcel
      wph cR wph cR rmrtannint.1 rpred renegcld wph cR cneg c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co wph cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co wph cR cneg c2 cR c3 cdiv co cmul co wph cR wph cR rmrtannint.1 rpred
      renegcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel
      wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld
      rpmulcld rpred readdcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv
      co c2 crp wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp
      a1i rpdivcld rpmulcld rpred readdcld wph c2 cR c3 cdiv co cmul co wph c2
      cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel
      wph 3rp a1i rpdivcld rpmulcld rpred readdcld jca wph cR cneg cR cneg c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cle wbr
      cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cle wbr wph cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co
      cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc
      co wph cR wph cR rmrtannint.1 rpred renegcld wph cR cneg c2 cR c3 cdiv
      co cmul co wph cR wph cR rmrtannint.1 rpred renegcld wph c2 cR c3 cdiv
      co cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3
      rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld rpred readdcld
      wph cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      wph cR cneg c2 cR c3 cdiv co cmul co wph cR wph cR rmrtannint.1 rpred
      renegcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel
      wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld
      rpmulcld rpred readdcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv
      co c2 crp wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp
      a1i rpdivcld rpmulcld rpred readdcld wph cc0 c2 cR c3 cdiv co cmul co
      cle wbr cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cle wbr wph c2
      cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph
      cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld rpge0d wph
      cR cneg c2 cR c3 cdiv co cmul co wph cR wph cR rmrtannint.1 rpred
      renegcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel
      wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld
      rpmulcld rpred addge01d mpbid wph cc0 c2 cR c3 cdiv co cmul co cle wbr
      cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co cle wbr wph c2 cR c3 cdiv
      co cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3
      rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld rpge0d wph cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co wph cR
      cneg c2 cR c3 cdiv co cmul co wph cR wph cR rmrtannint.1 rpred renegcld
      wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp
      a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld
      rpred readdcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp
      wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld
      rpmulcld rpred addge01d mpbid letrd wph cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co wph cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co wph cR cneg c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co wph cR cneg c2 cR c3 cdiv co
      cmul co wph cR wph cR rmrtannint.1 rpred renegcld wph c2 cR c3 cdiv co
      cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR c3
      rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld rpred readdcld
      wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp
      a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld
      rpred readdcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp
      wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld
      rpmulcld rpred readdcld leidd jca cR cneg cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co iccss syl2anc wph cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR cmul co caddc co cR cneg
      cicc wph cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co cR cR cneg c2 cR cmul co
      caddc co wph cR rmrtannint.1 rmrtannz wph cR rmrtannint.1 rmrtcenter
      eqtr4d oveq2d sseqtrd $.
  $( The first third of the interval misses zero. $)
  rmrtannaway0 $p |- ( ph -> -. 0 e. ( -u R [,] ( -u R + ( 2 x. ( R / 3 ) ) )
    ) ) $=
    wph cc0 cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel cc0
      cR cneg c2 cR c3 cdiv co cmul co caddc co cle wbr wph cR cneg c2 cR c3
      cdiv co cmul co caddc co cc0 clt wbr cc0 cR cneg c2 cR c3 cdiv co cmul
      co caddc co cle wbr wn wph cR cneg c2 cR c3 cdiv co cmul co caddc co cR
      c3 cdiv co cneg cc0 clt wph cR rmrtannint.1 rmrtannx wph cc0 cR c3 cdiv
      co clt wbr cR c3 cdiv co cneg cc0 clt wbr wph cR c3 cdiv co wph cR c3
      rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld rpgt0d wph cR c3 cdiv co
      wph cR c3 cdiv co wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i
      rpdivcld rpred lt0neg2d mpbid eqbrtrd wph cR cneg c2 cR c3 cdiv co cmul
      co caddc co cc0 wph cR cneg c2 cR c3 cdiv co cmul co wph cR wph cR
      rmrtannint.1 rpred renegcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3
      cdiv co c2 crp wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph
      3rp a1i rpdivcld rpmulcld rpred readdcld wph 0red ltnled mpbid wph cc0
      cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel cc0 cr
      wcel cR cneg cc0 cle wbr cc0 cR cneg c2 cR c3 cdiv co cmul co caddc co
      cle wbr w3a cc0 cR cneg c2 cR c3 cdiv co cmul co caddc co cle wbr wph cR
      cneg cr wcel cR cneg c2 cR c3 cdiv co cmul co caddc co cr wcel cc0 cR
      cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel cc0 cr wcel
      cR cneg cc0 cle wbr cc0 cR cneg c2 cR c3 cdiv co cmul co caddc co cle
      wbr w3a wb wph cR wph cR rmrtannint.1 rpred renegcld wph cR cneg c2 cR
      c3 cdiv co cmul co wph cR wph cR rmrtannint.1 rpred renegcld wph c2 cR
      c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph cR
      c3 rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld rpred readdcld
      cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cc0 elicc2 syl2anc cc0
      cr wcel cR cneg cc0 cle wbr cc0 cR cneg c2 cR c3 cdiv co cmul co caddc
      co cle wbr w3a cc0 cR cneg c2 cR c3 cdiv co cmul co caddc co cle wbr wi
      wph cc0 cr wcel cR cneg cc0 cle wbr cc0 cR cneg c2 cR c3 cdiv co cmul co
      caddc co cle wbr simp3 a1i sylbid mtod $.
  $( The third third of the interval misses zero. $)
  rmrtannaway2 $p |- ( ph -> -. 0 e. ( ( ( -u R + ( 2 x. ( R / 3 ) ) ) + ( 2
    x. ( R / 3 ) ) ) [,] ( ( ( -u R + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 )
    ) ) + ( 2 x. ( R / 3 ) ) ) ) ) $=
    wph cc0 cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel cR cneg c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cc0 cle
      wbr wph cc0 cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co clt wbr cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co cc0 cle wbr wn wph cc0 cR c3 cdiv co cR cneg
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co clt
      wph cR c3 cdiv co wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i
      rpdivcld rpgt0d wph cR rmrtannint.1 rmrtanny breqtrrd wph cc0 cR cneg c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co wph
      0red wph cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co wph cR cneg c2 cR c3 cdiv co cmul co wph cR wph cR rmrtannint.1 rpred
      renegcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel
      wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld
      rpmulcld rpred readdcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv
      co c2 crp wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp
      a1i rpdivcld rpmulcld rpred readdcld ltnled mpbid wph cc0 cR cneg c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co cicc co wcel cc0 cr wcel cR cneg c2 cR c3
      cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cc0 cle wbr
      cc0 cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cle wbr w3a cR cneg c2 cR c3
      cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cc0 cle wbr
      wph cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cr wcel cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cr wcel cc0 cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co cicc co wcel cc0 cr wcel cR cneg c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cc0 cle
      wbr cc0 cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co cle wbr w3a wb wph cR cneg
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co wph cR cneg
      c2 cR c3 cdiv co cmul co wph cR wph cR rmrtannint.1 rpred renegcld wph
      c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i
      wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld rpred
      readdcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel
      wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld
      rpmulcld rpred readdcld wph cR cneg c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co wph cR cneg c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co wph cR cneg c2
      cR c3 cdiv co cmul co wph cR wph cR rmrtannint.1 rpred renegcld wph c2
      cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel wph 2rp a1i wph
      cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld rpmulcld rpred
      readdcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv co c2 crp wcel
      wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp a1i rpdivcld
      rpmulcld rpred readdcld wph c2 cR c3 cdiv co cmul co wph c2 cR c3 cdiv
      co c2 crp wcel wph 2rp a1i wph cR c3 rmrtannint.1 c3 crp wcel wph 3rp
      a1i rpdivcld rpmulcld rpred readdcld cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cc0 elicc2 syl2anc cc0 cr wcel cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cc0 cle wbr cc0 cR cneg c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co cle wbr w3a cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cc0 cle wbr wi wph cc0 cr
      wcel cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cc0 cle wbr cc0 cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cle wbr
      simp2 a1i sylbid mtod $.
$}

${
  $d z R $.
  rmrtanntile.1 $e |- ( ph -> R e. RR+ ) $.
  $( One coordinate of this tile lies in an outer third, so the tile excludes
    the origin. $)
  rmrtannmiss00 $p |- ( ph -> -. 0 e. { z e. CC | ( ( Re ` z ) e. ( -u R [,] (
    -u R + ( 2 x. ( R / 3 ) ) ) ) /\ ( Im ` z ) e. ( -u R [,] ( -u R + ( 2 x.
    ( R / 3 ) ) ) ) ) } ) $=
    wph cc0 vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel wa vz cc crab wcel cc0 cR cneg cR cneg c2 cR c3
      cdiv co cmul co caddc co cicc co wcel wph cR rmrtanntile.1 rmrtannaway0
      wph cc0 vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel wa vz cc crab wcel wa cc0 cre cfv cc0 cR cneg cR
      cneg c2 cR c3 cdiv co cmul co caddc co cicc co cc0 cre cfv cc0 wceq wph
      cc0 vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc
      co wcel vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel wa vz cc crab wcel wa re0 a1i wph cc0 vz cv cre cfv cR cneg
      cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR
      cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc
      crab wcel wa cc0 cc wcel cc0 cre cfv cR cneg cR cneg c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel cc0 cim cfv cR cneg cR cneg c2 cR c3 cdiv
      co cmul co caddc co cicc co wcel wph cc0 vz cv cre cfv cR cneg cR cneg
      c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg cR
      cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab wcel
      wa cc0 vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel wa vz cc crab wcel cc0 cc wcel cc0 cre cfv cR cneg
      cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel cc0 cim cfv cR
      cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa wa wph
      cc0 vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc
      co wcel vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel wa vz cc crab wcel simpr vz cc0 c2 cR c3 cdiv co cmul co cR
      cneg cR cneg rmrtsqel sylib simprld eqeltrrd mtand $.
  $( One coordinate of this tile lies in an outer third, so the tile excludes
    the origin. $)
  rmrtannmiss01 $p |- ( ph -> -. 0 e. { z e. CC | ( ( Re ` z ) e. ( -u R [,] (
    -u R + ( 2 x. ( R / 3 ) ) ) ) /\ ( Im ` z ) e. ( ( -u R + ( 2 x. ( R / 3 )
    ) ) [,] ( ( -u R + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) ) ) } ) $=
    wph cc0 vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel wa vz cc crab wcel cc0 cR cneg cR cneg c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel wph cR rmrtanntile.1 rmrtannaway0 wph cc0
      vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel wa vz cc crab wcel wa cc0 cre cfv cc0 cR cneg cR cneg c2 cR c3 cdiv
      co cmul co caddc co cicc co cc0 cre cfv cc0 wceq wph cc0 vz cv cre cfv
      cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim
      cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc
      crab wcel wa re0 a1i wph cc0 vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv
      co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co
      cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co cicc co wcel wa vz cc crab wcel wa cc0 cc wcel cc0
      cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel
      cc0 cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3
      cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel
      wph cc0 vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel wa vz cc crab wcel wa cc0 vz cv cre cfv cR cneg cR cneg c2
      cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR
      c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab wcel cc0 cc
      wcel cc0 cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc
      co wcel cc0 cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel wa wa wph cc0 vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul
      co caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co
      caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co cicc co wcel wa vz cc crab wcel simpr vz cc0 c2 cR c3 cdiv
      co cmul co cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co rmrtsqel
      sylib simprld eqeltrrd mtand $.
  $( One coordinate of this tile lies in an outer third, so the tile excludes
    the origin. $)
  rmrtannmiss02 $p |- ( ph -> -. 0 e. { z e. CC | ( ( Re ` z ) e. ( -u R [,] (
    -u R + ( 2 x. ( R / 3 ) ) ) ) /\ ( Im ` z ) e. ( ( ( -u R + ( 2 x. ( R / 3
    ) ) ) + ( 2 x. ( R / 3 ) ) ) [,] ( ( ( -u R + ( 2 x. ( R / 3 ) ) ) + ( 2
    x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) ) ) } ) $=
    wph cc0 vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc
      co wcel wa vz cc crab wcel cc0 cR cneg cR cneg c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel wph cR rmrtanntile.1 rmrtannaway0 wph cc0 vz cv
      cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel
      vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz
      cc crab wcel wa cc0 cre cfv cc0 cR cneg cR cneg c2 cR c3 cdiv co cmul co
      caddc co cicc co cc0 cre cfv cc0 wceq wph cc0 vz cv cre cfv cR cneg cR
      cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab wcel wa
      re0 a1i wph cc0 vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel wa vz cc crab wcel wa cc0 cc wcel cc0 cre cfv cR
      cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel cc0 cim cfv
      cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc
      co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel wph cc0 vz cv
      cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel
      vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz
      cc crab wcel wa cc0 vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul
      co caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel wa vz cc crab wcel cc0 cc wcel cc0 cre cfv cR cneg
      cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel cc0 cim cfv cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa wa wph cc0 vz cv
      cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel
      vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz
      cc crab wcel simpr vz cc0 c2 cR c3 cdiv co cmul co cR cneg cR cneg c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co rmrtsqel
      sylib simprld eqeltrrd mtand $.
  $( One coordinate of this tile lies in an outer third, so the tile excludes
    the origin. $)
  rmrtannmiss10 $p |- ( ph -> -. 0 e. { z e. CC | ( ( Re ` z ) e. ( ( -u R + (
    2 x. ( R / 3 ) ) ) [,] ( ( -u R + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 )
    ) ) ) /\ ( Im ` z ) e. ( -u R [,] ( -u R + ( 2 x. ( R / 3 ) ) ) ) ) } ) $=
    wph cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel wa vz cc crab wcel cc0 cR cneg cR cneg c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel wph cR rmrtanntile.1 rmrtannaway0 wph cc0
      vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3
      cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel
      vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel wa vz cc crab wcel wa cc0 cim cfv cc0 cR cneg cR cneg c2 cR c3 cdiv
      co cmul co caddc co cicc co cc0 cim cfv cc0 wceq wph cc0 vz cv cre cfv
      cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv
      cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc
      crab wcel wa im0 a1i wph cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul
      co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel vz cv cim cfv cR cneg cR cneg c2 cR c3
      cdiv co cmul co caddc co cicc co wcel wa vz cc crab wcel wa cc0 cc wcel
      cc0 cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3
      cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel
      cc0 cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel wph cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel wa vz cc crab wcel wa cc0 vz cv cre cfv cR cneg c2
      cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg cR
      cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab wcel
      cc0 cc wcel cc0 cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel cc0 cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc
      co cicc co wcel wa wa wph cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co
      cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg cR cneg c2 cR c3
      cdiv co cmul co caddc co cicc co wcel wa vz cc crab wcel simpr vz cc0 c2
      cR c3 cdiv co cmul co cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg
      rmrtsqel sylib simprrd eqeltrrd mtand $.
  $( One coordinate of this tile lies in an outer third, so the tile excludes
    the origin. $)
  rmrtannmiss12 $p |- ( ph -> -. 0 e. { z e. CC | ( ( Re ` z ) e. ( ( -u R + (
    2 x. ( R / 3 ) ) ) [,] ( ( -u R + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 )
    ) ) ) /\ ( Im ` z ) e. ( ( ( -u R + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3
    ) ) ) [,] ( ( ( -u R + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) + ( 2
    x. ( R / 3 ) ) ) ) ) } ) $=
    wph cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel wa vz cc crab wcel cc0 cR cneg c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc
      co wcel wph cR rmrtanntile.1 rmrtannaway2 wph cc0 vz cv cre cfv cR cneg
      c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab wcel wa cc0
      cim cfv cc0 cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co cc0 cim
      cfv cc0 wceq wph cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co
      caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel wa vz cc crab wcel wa im0 a1i wph cc0 vz cv cre
      cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv
      cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc
      crab wcel wa cc0 cc wcel cc0 cre cfv cR cneg c2 cR c3 cdiv co cmul co
      caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co cicc co wcel cc0 cim cfv cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel wph cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co
      cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel wa vz cc crab wcel wa cc0 vz cv cre cfv cR
      cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab wcel cc0
      cc wcel cc0 cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel cc0 cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel
      wa wa wph cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc
      co wcel wa vz cc crab wcel simpr vz cc0 c2 cR c3 cdiv co cmul co cR cneg
      c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co rmrtsqel sylib simprrd eqeltrrd
      mtand $.
  $( One coordinate of this tile lies in an outer third, so the tile excludes
    the origin. $)
  rmrtannmiss20 $p |- ( ph -> -. 0 e. { z e. CC | ( ( Re ` z ) e. ( ( ( -u R +
    ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) [,] ( ( ( -u R + ( 2 x. ( R /
    3 ) ) ) + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) ) /\ ( Im ` z ) e. (
    -u R [,] ( -u R + ( 2 x. ( R / 3 ) ) ) ) ) } ) $=
    wph cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel wa vz cc crab wcel cc0 cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel wph cR rmrtanntile.1 rmrtannaway2 wph cc0 vz cv
      cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv
      cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel
      wa vz cc crab wcel wa cc0 cre cfv cc0 cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co cc0 cre cfv cc0 wceq wph cc0 vz cv cre cfv cR cneg c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg cR
      cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab wcel
      wa re0 a1i wph cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel wa vz cc crab wcel wa cc0 cc wcel cc0 cre
      cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel cc0 cim cfv
      cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel wph cc0
      vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv
      cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel
      wa vz cc crab wcel wa cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel wa vz cc crab wcel cc0 cc wcel cc0 cre cfv
      cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc
      co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel cc0 cim cfv cR
      cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa wa wph
      cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel wa vz cc crab wcel simpr vz cc0 c2 cR c3 cdiv co cmul co cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      cR cneg rmrtsqel sylib simprld eqeltrrd mtand $.
  $( One coordinate of this tile lies in an outer third, so the tile excludes
    the origin. $)
  rmrtannmiss21 $p |- ( ph -> -. 0 e. { z e. CC | ( ( Re ` z ) e. ( ( ( -u R +
    ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) [,] ( ( ( -u R + ( 2 x. ( R /
    3 ) ) ) + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) ) /\ ( Im ` z ) e. (
    ( -u R + ( 2 x. ( R / 3 ) ) ) [,] ( ( -u R + ( 2 x. ( R / 3 ) ) ) + ( 2 x.
    ( R / 3 ) ) ) ) ) } ) $=
    wph cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel wa vz cc crab wcel cc0 cR cneg c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc
      co wcel wph cR rmrtanntile.1 rmrtannaway2 wph cc0 vz cv cre cfv cR cneg
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg c2
      cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab wcel wa cc0
      cre cfv cc0 cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co cc0 cre
      cfv cc0 wceq wph cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co
      caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co cicc co wcel wa vz cc crab wcel wa re0 a1i wph cc0 vz cv cre
      cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv
      cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab
      wcel wa cc0 cc wcel cc0 cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel cc0 cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc
      co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel wph cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co
      cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co cicc co wcel wa vz cc crab wcel wa cc0 vz cv cre cfv
      cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc
      co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR
      cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab
      wcel cc0 cc wcel cc0 cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel cc0 cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel wa wa wph cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co
      caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co cicc co wcel wa vz cc crab wcel simpr vz cc0 c2 cR c3 cdiv
      co cmul co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co rmrtsqel
      sylib simprld eqeltrrd mtand $.
  $( One coordinate of this tile lies in an outer third, so the tile excludes
    the origin. $)
  rmrtannmiss22 $p |- ( ph -> -. 0 e. { z e. CC | ( ( Re ` z ) e. ( ( ( -u R +
    ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) [,] ( ( ( -u R + ( 2 x. ( R /
    3 ) ) ) + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) ) /\ ( Im ` z ) e. (
    ( ( -u R + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) [,] ( ( ( -u R + (
    2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) ) ) } )
    $=
    wph cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel wa vz cc crab wcel cc0 cR cneg c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc
      co wcel wph cR rmrtanntile.1 rmrtannaway2 wph cc0 vz cv cre cfv cR cneg
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab wcel wa cc0
      cre cfv cc0 cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co cc0 cre
      cfv cc0 wceq wph cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel wa vz cc crab wcel wa re0 a1i wph cc0 vz cv cre
      cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv
      cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc
      co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab
      wcel wa cc0 cc wcel cc0 cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel cc0 cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel wph cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel wa vz cc crab wcel wa cc0 vz cv cre cfv cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab wcel cc0 cc
      wcel cc0 cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel
      cc0 cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa wa
      wph cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel wa vz cc crab wcel simpr vz cc0 c2 cR c3 cdiv co cmul co cR cneg c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      rmrtsqel sylib simprld eqeltrrd mtand $.
$}

${
  $d z R $.
  rmrtann.1 $e |- ( ph -> R e. RR+ ) $.
  rmrtann.2 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( -u R [,] ( -u R + ( 2
    x. R ) ) ) /\ ( Im ` z ) e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ) } C_ A )
    $.
  $( An outer tile of the three by three subdivision belongs to the punctured
    domain. $)
  rmrtann00 $p |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( -u R [,] ( -u R + ( 2
    x. ( R / 3 ) ) ) ) /\ ( Im ` z ) e. ( -u R [,] ( -u R + ( 2 x. ( R / 3 ) )
    ) ) ) } C_ ( A \ { 0 } ) ) $=
    wph vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc
      co wcel vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel wa vz cc crab cA wss cc0 vz cv cre cfv cR cneg cR cneg c2
      cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg cR
      cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab wcel
      wn wa vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel wa vz cc crab cA cc0 csn cdif wss wph vz cv cre
      cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv
      cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel
      wa vz cc crab cA wss cc0 vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel vz cv cim cfv cR cneg cR cneg c2 cR c3
      cdiv co cmul co caddc co cicc co wcel wa vz cc crab wcel wn wph vz cv
      cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel
      vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel wa vz cc crab vz cv cre cfv cR cneg cR cneg c2 cR cmul co caddc co
      cicc co wcel vz cv cim cfv cR cneg cR cneg c2 cR cmul co caddc co cicc
      co wcel wa vz cc crab cA wph vz c2 cR cmul co c2 cR c3 cdiv co cmul co
      cR cneg cR cneg cR cneg cR cneg wph cR rmrtann.1 rmrtannint0 wph cR
      rmrtann.1 rmrtannint0 rmrtsqss rmrtann.2 sstrd wph vz cR rmrtann.1
      rmrtannmiss00 jca vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel wa vz cc crab cA cc0 ssdifsn sylibr $.
  $( An outer tile of the three by three subdivision belongs to the punctured
    domain. $)
  rmrtann01 $p |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( -u R [,] ( -u R + ( 2
    x. ( R / 3 ) ) ) ) /\ ( Im ` z ) e. ( ( -u R + ( 2 x. ( R / 3 ) ) ) [,] (
    ( -u R + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) ) ) } C_ ( A \ { 0 }
    ) ) $=
    wph vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc
      co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc
      co wcel wa vz cc crab cA wss cc0 vz cv cre cfv cR cneg cR cneg c2 cR c3
      cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3
      cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab wcel wn wa vz cv
      cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel
      vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3
      cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel
      wa vz cc crab cA cc0 csn cdif wss wph vz cv cre cfv cR cneg cR cneg c2
      cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR
      c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab cA wss cc0 vz
      cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel wa vz cc crab wcel wn wph vz cv cre cfv cR cneg cR cneg c2 cR c3
      cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3
      cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab vz cv cre cfv cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel vz cv cim cfv cR cneg
      cR cneg c2 cR cmul co caddc co cicc co wcel wa vz cc crab cA wph vz c2
      cR cmul co c2 cR c3 cdiv co cmul co cR cneg cR cneg c2 cR c3 cdiv co
      cmul co caddc co cR cneg cR cneg wph cR rmrtann.1 rmrtannint0 wph cR
      rmrtann.1 rmrtannint1 rmrtsqss rmrtann.2 sstrd wph vz cR rmrtann.1
      rmrtannmiss01 jca vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co
      caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co cicc co wcel wa vz cc crab cA cc0 ssdifsn sylibr $.
  $( An outer tile of the three by three subdivision belongs to the punctured
    domain. $)
  rmrtann02 $p |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( -u R [,] ( -u R + ( 2
    x. ( R / 3 ) ) ) ) /\ ( Im ` z ) e. ( ( ( -u R + ( 2 x. ( R / 3 ) ) ) + (
    2 x. ( R / 3 ) ) ) [,] ( ( ( -u R + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3
    ) ) ) + ( 2 x. ( R / 3 ) ) ) ) ) } C_ ( A \ { 0 } ) ) $=
    wph vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc
      co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel wa vz cc crab cA wss cc0 vz cv cre cfv cR cneg cR cneg c2 cR c3
      cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3
      cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co cicc co wcel wa vz cc crab wcel wn wa vz cv cre
      cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv
      cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc
      crab cA cc0 csn cdif wss wph vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv
      co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel wa vz cc crab cA wss cc0 vz cv cre cfv cR
      cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim
      cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab
      wcel wn wph vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc
      co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel wa vz cc crab vz cv cre cfv cR cneg cR cneg c2 cR cmul co
      caddc co cicc co wcel vz cv cim cfv cR cneg cR cneg c2 cR cmul co caddc
      co cicc co wcel wa vz cc crab cA wph vz c2 cR cmul co c2 cR c3 cdiv co
      cmul co cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co cR cneg cR cneg wph cR rmrtann.1 rmrtannint0 wph cR
      rmrtann.1 rmrtannint2 rmrtsqss rmrtann.2 sstrd wph vz cR rmrtann.1
      rmrtannmiss02 jca vz cv cre cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel wa vz cc crab cA cc0 ssdifsn sylibr $.
  $( An outer tile of the three by three subdivision belongs to the punctured
    domain. $)
  rmrtann10 $p |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( ( -u R + ( 2 x. ( R /
    3 ) ) ) [,] ( ( -u R + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) ) /\ (
    Im ` z ) e. ( -u R [,] ( -u R + ( 2 x. ( R / 3 ) ) ) ) ) } C_ ( A \ { 0 }
    ) ) $=
    wph vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel wa vz cc crab cA wss cc0 vz cv cre cfv cR cneg c2 cR c3
      cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg cR cneg
      c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab wcel wn wa
      vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3
      cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel
      vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel wa vz cc crab cA cc0 csn cdif wss wph vz cv cre cfv cR cneg c2 cR
      c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg cR
      cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab cA wss
      cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel wa vz cc crab wcel wn wph vz cv cre cfv cR cneg c2 cR c3
      cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg cR cneg
      c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab vz cv cre
      cfv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel vz cv cim cfv cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa vz cc crab cA wph vz
      c2 cR cmul co c2 cR c3 cdiv co cmul co cR cneg c2 cR c3 cdiv co cmul co
      caddc co cR cneg cR cneg cR cneg wph cR rmrtann.1 rmrtannint1 wph cR
      rmrtann.1 rmrtannint0 rmrtsqss rmrtann.2 sstrd wph vz cR rmrtann.1
      rmrtannmiss10 jca vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc
      co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel wa vz cc crab cA cc0 ssdifsn sylibr $.
  $( An outer tile of the three by three subdivision belongs to the punctured
    domain. $)
  rmrtann12 $p |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( ( -u R + ( 2 x. ( R /
    3 ) ) ) [,] ( ( -u R + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) ) /\ (
    Im ` z ) e. ( ( ( -u R + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) [,] (
    ( ( -u R + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 )
    ) ) ) ) } C_ ( A \ { 0 } ) ) $=
    wph vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel wa vz cc crab cA wss cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co
      cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel wa vz cc crab wcel wn wa vz cv cre cfv cR
      cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab cA cc0
      csn cdif wss wph vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co
      cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc
      co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel wa vz cc crab cA wss cc0 vz cv cre cfv cR cneg c2 cR c3
      cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3
      cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co cicc co wcel wa vz cc crab wcel wn wph vz cv
      cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv
      cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc
      crab vz cv cre cfv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel
      vz cv cim cfv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa vz
      cc crab cA wph vz c2 cR cmul co c2 cR c3 cdiv co cmul co cR cneg c2 cR
      c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co caddc co cR cneg cR cneg wph cR rmrtann.1
      rmrtannint1 wph cR rmrtann.1 rmrtannint2 rmrtsqss rmrtann.2 sstrd wph vz
      cR rmrtann.1 rmrtannmiss12 jca vz cv cre cfv cR cneg c2 cR c3 cdiv co
      cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel wa vz cc crab cA cc0 ssdifsn sylibr $.
  $( An outer tile of the three by three subdivision belongs to the punctured
    domain. $)
  rmrtann20 $p |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( ( ( -u R + ( 2 x. ( R
    / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) [,] ( ( ( -u R + ( 2 x. ( R / 3 ) ) ) + (
    2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) ) /\ ( Im ` z ) e. ( -u R [,] (
    -u R + ( 2 x. ( R / 3 ) ) ) ) ) } C_ ( A \ { 0 } ) ) $=
    wph vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel
      vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel wa vz cc crab cA wss cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel vz cv cim cfv cR cneg cR cneg c2 cR c3
      cdiv co cmul co caddc co cicc co wcel wa vz cc crab wcel wn wa vz cv cre
      cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv
      cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc
      crab cA cc0 csn cdif wss wph vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co cicc co wcel vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel wa vz cc crab cA wss cc0 vz cv cre cfv cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg
      cR cneg c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab
      wcel wn wph vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc
      co wcel vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co cmul co caddc co
      cicc co wcel wa vz cc crab vz cv cre cfv cR cneg cR cneg c2 cR cmul co
      caddc co cicc co wcel vz cv cim cfv cR cneg cR cneg c2 cR cmul co caddc
      co cicc co wcel wa vz cc crab cA wph vz c2 cR cmul co c2 cR c3 cdiv co
      cmul co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co cR cneg cR cneg cR cneg wph cR rmrtann.1 rmrtannint2 wph cR
      rmrtann.1 rmrtannint0 rmrtsqss rmrtann.2 sstrd wph vz cR rmrtann.1
      rmrtannmiss20 jca vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel vz cv cim cfv cR cneg cR cneg c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel wa vz cc crab cA cc0 ssdifsn sylibr $.
  $( An outer tile of the three by three subdivision belongs to the punctured
    domain. $)
  rmrtann21 $p |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( ( ( -u R + ( 2 x. ( R
    / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) [,] ( ( ( -u R + ( 2 x. ( R / 3 ) ) ) + (
    2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) ) /\ ( Im ` z ) e. ( ( -u R + (
    2 x. ( R / 3 ) ) ) [,] ( ( -u R + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 )
    ) ) ) ) } C_ ( A \ { 0 } ) ) $=
    wph vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel
      vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3
      cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel
      wa vz cc crab cA wss cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co
      caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co cicc co wcel wa vz cc crab wcel wn wa vz cv cre cfv cR cneg
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg c2
      cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab cA cc0 csn
      cdif wss wph vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc
      co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co cR cneg
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc
      co wcel wa vz cc crab cA wss cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co
      cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co cicc co wcel wa vz cc crab wcel wn wph vz cv cre cfv
      cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc
      co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR
      cneg c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab vz
      cv cre cfv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel vz cv cim
      cfv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa vz cc crab cA
      wph vz c2 cR cmul co c2 cR c3 cdiv co cmul co cR cneg c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv
      co cmul co caddc co cR cneg cR cneg wph cR rmrtann.1 rmrtannint2 wph cR
      rmrtann.1 rmrtannint1 rmrtsqss rmrtann.2 sstrd wph vz cR rmrtann.1
      rmrtannmiss21 jca vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co
      caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul
      co caddc co cicc co wcel wa vz cc crab cA cc0 ssdifsn sylibr $.
  $( An outer tile of the three by three subdivision belongs to the punctured
    domain. $)
  rmrtann22 $p |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( ( ( -u R + ( 2 x. ( R
    / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) [,] ( ( ( -u R + ( 2 x. ( R / 3 ) ) ) + (
    2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) ) /\ ( Im ` z ) e. ( ( ( -u R +
    ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) [,] ( ( ( -u R + ( 2 x. ( R /
    3 ) ) ) + ( 2 x. ( R / 3 ) ) ) + ( 2 x. ( R / 3 ) ) ) ) ) } C_ ( A \ { 0 }
    ) ) $=
    wph vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel
      vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz
      cc crab cA wss cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co
      caddc co cicc co wcel wa vz cc crab wcel wn wa vz cv cre cfv cR cneg c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2
      cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab cA cc0 csn cdif
      wss wph vz cv cre cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cicc co
      wcel wa vz cc crab cA wss cc0 vz cv cre cfv cR cneg c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3 cdiv co
      cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv
      co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co
      cmul co caddc co cicc co wcel wa vz cc crab wcel wn wph vz cv cre cfv cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      cR cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc
      co c2 cR c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg
      c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR
      cneg c2 cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co
      c2 cR c3 cdiv co cmul co caddc co cicc co wcel wa vz cc crab vz cv cre
      cfv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel vz cv cim cfv cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa vz cc crab cA wph vz
      c2 cR cmul co c2 cR c3 cdiv co cmul co cR cneg c2 cR c3 cdiv co cmul co
      caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR c3 cdiv co cmul
      co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg cR cneg wph cR
      rmrtann.1 rmrtannint2 wph cR rmrtann.1 rmrtannint2 rmrtsqss rmrtann.2
      sstrd wph vz cR rmrtann.1 rmrtannmiss22 jca vz cv cre cfv cR cneg c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2
      cR c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR
      c3 cdiv co cmul co caddc co cicc co wcel vz cv cim cfv cR cneg c2 cR c3
      cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co cR cneg c2 cR
      c3 cdiv co cmul co caddc co c2 cR c3 cdiv co cmul co caddc co c2 cR c3
      cdiv co cmul co caddc co cicc co wcel wa vz cc crab cA cc0 ssdifsn
      sylibr $.
$}

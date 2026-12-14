${
  $d r A $.
  $d r L $.
  $d r I $.
  rmbleval.1 $e |- ( ph -> L : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 )
    ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmbleval.2 $e |- ( ph -> I e. NN ) $.
  rmbleval.3 $e |- ( ph -> Z e. A ) $.
  $( Each term of a sequence of normalized maps has complex values on the
    source. $)
  rmbleval $p |- ( ph -> ( ( L ` I ) ` Z ) e. CC ) $=
    wph cZ cI cL cfv cfv cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cI cL cfv
      cfv cc wcel wph cA cc0 c1 cabs cmin ccom cbl cfv co cZ cI cL cfv wph cA
      cI cL cfv vr wph cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa
      vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab cI cL rmbleval.1
      rmbleval.2 ffvelcdmd rmbllmf rmbleval.3 ffvelcdmd cc0 c1 cabs cmin ccom
      cbl cfv co cc cZ cI cL cfv cfv rmdkbss sseli syl $.
$}

${
  $d x n $.
  $d x D $.
  $d x L $.
  $d x Y $.
  $d n Y $.
  rmblept.1 $e |- ( ph -> A. x e. D ( n e. NN |-> ( ( L ` n ) ` x ) ) e. dom
    ~~> ) $.
  rmblept.2 $e |- ( ph -> Y e. D ) $.
  $( Extract the value of the limit at a point of the dense subset. $)
  rmblept $p |- ( ph -> ( n e. NN |-> ( ( L ` n ) ` Y ) ) ~~> ( ~~> ` ( n e.
    NN |-> ( ( L ` n ) ` Y ) ) ) ) $=
    wph vn cn cY vn cv cL cfv cfv cmpt cli cdm wcel vn cn cY vn cv cL cfv cfv
      cmpt vn cn cY vn cv cL cfv cfv cmpt cli cfv cli wbr wph vn cn vx cv vn
      cv cL cfv cfv cmpt cli cdm wcel vn cn cY vn cv cL cfv cfv cmpt cli cdm
      wcel vx cD cY vx cv cY wceq vn cn vx cv vn cv cL cfv cfv cmpt vn cn cY
      vn cv cL cfv cfv cmpt cli cdm vx cv cY wceq vn cn vx cv vn cv cL cfv cfv
      cY vn cv cL cfv cfv vx cv cY vn cv cL cfv fveq2 mpteq2dv eleq1d
      rmblept.1 rmblept.2 rspcdva vn cn cY vn cv cL cfv cfv cmpt climdm sylib
      $.
$}

${
  $d j t n $.
  $d j ph $.
  $d j L $.
  $d j Y $.
  $d j P $.
  $d j C $.
  $d t ph $.
  $d t L $.
  $d t Y $.
  $d t P $.
  $d t C $.
  $d n L $.
  $d n Y $.
  rmbleptlim.1 $e |- ( ph -> ( n e. NN |-> ( ( L ` n ) ` Y ) ) ~~> P ) $.
  rmbleptlim.2 $e |- ( ph -> C e. RR+ ) $.
  $( Unpack pointwise convergence as an eventual estimate at the specified
    point. $)
  rmbletail $p |- ( ph -> E. j e. NN A. t e. ( ZZ>= ` j ) ( abs ` ( ( ( L ` t
    ) ` Y ) - P ) ) < C ) $=
    wph cP cY vt cv cL cfv cfv cC vj vt vn cn cY vn cv cL cfv cfv cmpt c1 cn
      nnuz c1 cz wcel wph 1z a1i rmbleptlim.2 vt cv cn wcel vt cv vn cn cY vn
      cv cL cfv cfv cmpt cfv cY vt cv cL cfv cfv wceq wph vn vt cv cY vn cv cL
      cfv cfv cY vt cv cL cfv cfv cn vn cn cY vn cv cL cfv cfv cmpt vn cv vt
      cv wceq cY vn cv cL cfv vt cv cL cfv vn cv vt cv cL fveq2 fveq1d vn cn
      cY vn cv cL cfv cfv cmpt eqid cY vt cv cL cfv fvex fvmpt adantl
      rmbleptlim.1 climi2 $.
$}

${
  $d i y $.
  $d i A $.
  $d i V $.
  $d i L $.
  $d i X $.
  $d i Z $.
  $d i C $.
  $d i I $.
  $d y A $.
  $d y V $.
  $d y L $.
  $d y X $.
  $d y Z $.
  $d y C $.
  $d y I $.
  rmbleosc.1 $e |- ( ph -> A. y e. ( V i^i A ) A. i e. NN ( abs ` ( ( ( L ` i
    ) ` y ) - ( ( L ` i ) ` X ) ) ) < C ) $.
  rmbleosc.2 $e |- ( ph -> Z e. ( V i^i A ) ) $.
  rmbleosc.3 $e |- ( ph -> I e. NN ) $.
  $( Specialize the common oscillation estimate at an arbitrary index and a
    point of the neighborhood. $)
  rmbleosc $p |- ( ph -> ( abs ` ( ( ( L ` I ) ` Z ) - ( ( L ` I ) ` X ) ) ) <
    C ) $=
    wph cZ vi cv cL cfv cfv cX vi cv cL cfv cfv cmin co cabs cfv cC clt wbr cZ
      cI cL cfv cfv cX cI cL cfv cfv cmin co cabs cfv cC clt wbr vi cn cI vi
      cv cI wceq cZ vi cv cL cfv cfv cX vi cv cL cfv cfv cmin co cabs cfv cZ
      cI cL cfv cfv cX cI cL cfv cfv cmin co cabs cfv cC clt vi cv cI wceq cZ
      vi cv cL cfv cfv cX vi cv cL cfv cfv cmin co cZ cI cL cfv cfv cX cI cL
      cfv cfv cmin co cabs vi cv cI wceq cZ vi cv cL cfv cfv cZ cI cL cfv cfv
      cX vi cv cL cfv cfv cX cI cL cfv cfv cmin vi cv cI wceq cZ vi cv cL cfv
      cI cL cfv vi cv cI cL fveq2 fveq1d vi cv cI wceq cX vi cv cL cfv cI cL
      cfv vi cv cI cL fveq2 fveq1d oveq12d fveq2d breq1d wph vy cv vi cv cL
      cfv cfv cX vi cv cL cfv cfv cmin co cabs cfv cC clt wbr vi cn wral cZ vi
      cv cL cfv cfv cX vi cv cL cfv cfv cmin co cabs cfv cC clt wbr vi cn wral
      vy cV cA cin cZ vy cv cZ wceq vy cv vi cv cL cfv cfv cX vi cv cL cfv cfv
      cmin co cabs cfv cC clt wbr cZ vi cv cL cfv cfv cX vi cv cL cfv cfv cmin
      co cabs cfv cC clt wbr vi cn vy cv cZ wceq vy cv vi cv cL cfv cfv cX vi
      cv cL cfv cfv cmin co cabs cfv cZ vi cv cL cfv cfv cX vi cv cL cfv cfv
      cmin co cabs cfv cC clt vy cv cZ wceq vy cv vi cv cL cfv cfv cX vi cv cL
      cfv cfv cmin co cZ vi cv cL cfv cfv cX vi cv cL cfv cfv cmin co cabs vy
      cv cZ wceq vy cv vi cv cL cfv cfv cZ vi cv cL cfv cfv cX vi cv cL cfv
      cfv cX vi cv cL cfv cfv cmin vy cv cZ vi cv cL cfv fveq2 vy cv cZ wceq
      cX vi cv cL cfv cfv eqidd oveq12d fveq2d breq1d ralbidv rmbleosc.1
      rmbleosc.2 rspcdva rmbleosc.3 rspcdva $.
$}

${
  $d i y t r $.
  $d i A $.
  $d i V $.
  $d i L $.
  $d i X $.
  $d i Y $.
  $d i Z $.
  $d i C $.
  $d i I $.
  $d i P $.
  $d i J $.
  $d y A $.
  $d y V $.
  $d y L $.
  $d y X $.
  $d y Y $.
  $d y Z $.
  $d y C $.
  $d y I $.
  $d y P $.
  $d y J $.
  $d t A $.
  $d t V $.
  $d t L $.
  $d t X $.
  $d t Y $.
  $d t Z $.
  $d t C $.
  $d t I $.
  $d t P $.
  $d t J $.
  $d r A $.
  $d r V $.
  $d r L $.
  $d r X $.
  $d r Y $.
  $d r Z $.
  $d r C $.
  $d r I $.
  $d r P $.
  $d r J $.
  rmblenear.1 $e |- ( ph -> L : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmblenear.2 $e |- ( ph -> C e. RR+ ) $.
  rmblenear.3 $e |- ( ph -> X e. A ) $.
  rmblenear.4 $e |- ( ph -> Y e. ( V i^i A ) ) $.
  rmblenear.5 $e |- ( ph -> P e. CC ) $.
  rmblenear.6 $e |- ( ph -> A. y e. ( V i^i A ) A. i e. NN ( abs ` ( ( ( L ` i
    ) ` y ) - ( ( L ` i ) ` X ) ) ) < ( ( ( C / 2 ) / 2 ) / 2 ) ) $.
  rmblenear.7 $e |- ( ph -> J e. NN ) $.
  rmblenear.8 $e |- ( ph -> A. t e. ( ZZ>= ` J ) ( abs ` ( ( ( L ` t ) ` Y ) -
    P ) ) < ( ( C / 2 ) / 2 ) ) $.
  rmblenear.9 $e |- ( ph -> Z e. ( V i^i A ) ) $.
  rmblenear.10 $e |- ( ph -> I e. ( ZZ>= ` J ) ) $.
  $( A common neighborhood controls the error at every point there. Compare
    with the center, then with a dense point, then with the limit at that
    dense point. $)
  rmblenear $p |- ( ph -> ( abs ` ( ( ( L ` I ) ` Z ) - P ) ) < ( C / 2 ) ) $=
    wph cZ cI cL cfv cfv cP cY cI cL cfv cfv cC c2 cdiv co wph cA cI cL cZ vr
      rmblenear.1 wph cJ cn wcel cI cJ cuz cfv wcel cI cn wcel rmblenear.7
      rmblenear.10 cI cJ eluznn syl2anc wph cV cA cZ rmblenear.9 elin2d
      rmbleval rmblenear.5 wph cA cI cL cY vr rmblenear.1 wph cJ cn wcel cI cJ
      cuz cfv wcel cI cn wcel rmblenear.7 rmblenear.10 cI cJ eluznn syl2anc
      wph cV cA cY rmblenear.4 elin2d rmbleval wph cC c2 cdiv co wph cC c2
      rmblenear.2 c2 crp wcel wph 2rp a1i rpdivcld rpred wph cZ cI cL cfv cfv
      cY cI cL cfv cfv cX cI cL cfv cfv cC c2 cdiv co c2 cdiv co wph cA cI cL
      cZ vr rmblenear.1 wph cJ cn wcel cI cJ cuz cfv wcel cI cn wcel
      rmblenear.7 rmblenear.10 cI cJ eluznn syl2anc wph cV cA cZ rmblenear.9
      elin2d rmbleval wph cA cI cL cY vr rmblenear.1 wph cJ cn wcel cI cJ cuz
      cfv wcel cI cn wcel rmblenear.7 rmblenear.10 cI cJ eluznn syl2anc wph cV
      cA cY rmblenear.4 elin2d rmbleval wph cA cI cL cX vr rmblenear.1 wph cJ
      cn wcel cI cJ cuz cfv wcel cI cn wcel rmblenear.7 rmblenear.10 cI cJ
      eluznn syl2anc rmblenear.3 rmbleval wph cC c2 cdiv co c2 cdiv co wph cC
      c2 cdiv co c2 wph cC c2 rmblenear.2 c2 crp wcel wph 2rp a1i rpdivcld c2
      crp wcel wph 2rp a1i rpdivcld rpred wph vy cA cC c2 cdiv co c2 cdiv co
      c2 cdiv co vi cI cL cV cX cZ rmblenear.6 rmblenear.9 wph cJ cn wcel cI
      cJ cuz cfv wcel cI cn wcel rmblenear.7 rmblenear.10 cI cJ eluznn syl2anc
      rmbleosc wph cY cI cL cfv cfv cX cI cL cfv cfv cmin co cabs cfv cX cI cL
      cfv cfv cY cI cL cfv cfv cmin co cabs cfv cC c2 cdiv co c2 cdiv co c2
      cdiv co clt wph cY cI cL cfv cfv cX cI cL cfv cfv wph cA cI cL cY vr
      rmblenear.1 wph cJ cn wcel cI cJ cuz cfv wcel cI cn wcel rmblenear.7
      rmblenear.10 cI cJ eluznn syl2anc wph cV cA cY rmblenear.4 elin2d
      rmbleval wph cA cI cL cX vr rmblenear.1 wph cJ cn wcel cI cJ cuz cfv
      wcel cI cn wcel rmblenear.7 rmblenear.10 cI cJ eluznn syl2anc
      rmblenear.3 rmbleval abssubd wph vy cA cC c2 cdiv co c2 cdiv co c2 cdiv
      co vi cI cL cV cX cY rmblenear.6 rmblenear.4 wph cJ cn wcel cI cJ cuz
      cfv wcel cI cn wcel rmblenear.7 rmblenear.10 cI cJ eluznn syl2anc
      rmbleosc eqbrtrrd abs3lemd wph cY vt cv cL cfv cfv cP cmin co cabs cfv
      cC c2 cdiv co c2 cdiv co clt wbr cY cI cL cfv cfv cP cmin co cabs cfv cC
      c2 cdiv co c2 cdiv co clt wbr vt cJ cuz cfv cI vt cv cI wceq cY vt cv cL
      cfv cfv cP cmin co cabs cfv cY cI cL cfv cfv cP cmin co cabs cfv cC c2
      cdiv co c2 cdiv co clt vt cv cI wceq cY vt cv cL cfv cfv cP cmin co cY
      cI cL cfv cfv cP cmin co cabs vt cv cI wceq cY vt cv cL cfv cfv cY cI cL
      cfv cfv cP cP cmin vt cv cI wceq cY vt cv cL cfv cI cL cfv vt cv cI cL
      fveq2 fveq1d vt cv cI wceq cP eqidd oveq12d fveq2d breq1d rmblenear.8
      rmblenear.10 rspcdva abs3lemd $.
$}

${
  $d w I $.
  $d w L $.
  $d w K $.
  rmblereval.1 $e |- ( ph -> I e. NN ) $.
  rmblereval.2 $e |- ( ph -> Z e. K ) $.
  $( Evaluate a term of the sequence of restrictions to a fixed subset. $)
  rmblereval $p |- ( ph -> ( ( ( w e. NN |-> ( ( L ` w ) |` K ) ) ` I ) ` Z )
    = ( ( L ` I ) ` Z ) ) $=
    wph cZ cI vw cn vw cv cL cfv cK cres cmpt cfv cfv cZ cI cL cfv cK cres cfv
      cZ cI cL cfv cfv wph cZ cI vw cn vw cv cL cfv cK cres cmpt cfv cI cL cfv
      cK cres wph cI cn wcel cI vw cn vw cv cL cfv cK cres cmpt cfv cI cL cfv
      cK cres wceq rmblereval.1 vw cI vw cv cL cfv cK cres cI cL cfv cK cres
      cn vw cn vw cv cL cfv cK cres cmpt vw cv cI wceq vw cv cL cfv cI cL cfv
      cK vw cv cI cL fveq2 reseq1d vw cn vw cv cL cfv cK cres cmpt eqid cI cL
      cfv cK cI cL fvex resex fvmpt syl fveq1d wph cZ cK cI cL cfv
      rmblereval.2 fvresd eqtrd $.
$}

${
  $d i y t r w $.
  $d i A $.
  $d i V $.
  $d i L $.
  $d i X $.
  $d i Y $.
  $d i Z $.
  $d i C $.
  $d i I $.
  $d i P $.
  $d i J $.
  $d i K $.
  $d i M $.
  $d y A $.
  $d y V $.
  $d y L $.
  $d y X $.
  $d y Y $.
  $d y Z $.
  $d y C $.
  $d y I $.
  $d y P $.
  $d y J $.
  $d y K $.
  $d y M $.
  $d t A $.
  $d t V $.
  $d t L $.
  $d t X $.
  $d t Y $.
  $d t Z $.
  $d t C $.
  $d t I $.
  $d t P $.
  $d t J $.
  $d t K $.
  $d t M $.
  $d r A $.
  $d r V $.
  $d r L $.
  $d r X $.
  $d r Y $.
  $d r Z $.
  $d r C $.
  $d r I $.
  $d r P $.
  $d r J $.
  $d r K $.
  $d r M $.
  $d w A $.
  $d w V $.
  $d w L $.
  $d w X $.
  $d w Y $.
  $d w Z $.
  $d w C $.
  $d w I $.
  $d w P $.
  $d w J $.
  $d w K $.
  $d w M $.
  rmblestep.1 $e |- ( ph -> L : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmblestep.2 $e |- ( ph -> C e. RR+ ) $.
  rmblestep.3 $e |- ( ph -> X e. A ) $.
  rmblestep.4 $e |- ( ph -> Y e. ( V i^i A ) ) $.
  rmblestep.5 $e |- ( ph -> P e. CC ) $.
  rmblestep.6 $e |- ( ph -> A. y e. ( V i^i A ) A. i e. NN ( abs ` ( ( ( L ` i
    ) ` y ) - ( ( L ` i ) ` X ) ) ) < ( ( ( C / 2 ) / 2 ) / 2 ) ) $.
  rmblestep.7 $e |- ( ph -> J e. NN ) $.
  rmblestep.8 $e |- ( ph -> A. t e. ( ZZ>= ` J ) ( abs ` ( ( ( L ` t ) ` Y ) -
    P ) ) < ( ( C / 2 ) / 2 ) ) $.
  rmblestep.9 $e |- ( ph -> K C_ A ) $.
  rmblestep.10 $e |- ( ph -> I e. ( ZZ>= ` J ) ) $.
  rmblestep.11 $e |- ( ph -> M e. ( ZZ>= ` I ) ) $.
  rmblestep.12 $e |- ( ph -> Z e. ( V i^i K ) ) $.
  $( Two sufficiently late terms of the restricted sequence are both close to
    the same value on the entire neighborhood. $)
  rmblestep $p |- ( ph -> ( abs ` ( ( ( ( w e. NN |-> ( ( L ` w ) |` K ) ) ` I
    ) ` Z ) - ( ( ( w e. NN |-> ( ( L ` w ) |` K ) ) ` M ) ` Z ) ) ) < C ) $=
    wph cZ cI vw cn vw cv cL cfv cK cres cmpt cfv cfv cZ cM vw cn vw cv cL cfv
      cK cres cmpt cfv cfv cmin co cabs cfv cC clt wbr cZ cI cL cfv cfv cZ cM
      cL cfv cfv cmin co cabs cfv cC clt wbr wph cZ cI cL cfv cfv cZ cM cL cfv
      cfv cP cC wph cA cI cL cZ vr rmblestep.1 wph cJ cn wcel cI cJ cuz cfv
      wcel cI cn wcel rmblestep.7 rmblestep.10 cI cJ eluznn syl2anc wph cK cA
      cZ rmblestep.9 wph cV cK cZ rmblestep.12 elin2d sseldd rmbleval wph cA
      cM cL cZ vr rmblestep.1 wph cJ cn wcel cM cJ cuz cfv wcel cM cn wcel
      rmblestep.7 wph cM cI cuz cfv wcel cI cJ cuz cfv wcel cM cJ cuz cfv wcel
      rmblestep.11 rmblestep.10 cI cM cJ uztrn syl2anc cM cJ eluznn syl2anc
      wph cK cA cZ rmblestep.9 wph cV cK cZ rmblestep.12 elin2d sseldd
      rmbleval rmblestep.5 wph cC rmblestep.2 rpred wph vy vt cA cC cP vi cI
      cJ cL cV cX cY cZ vr rmblestep.1 rmblestep.2 rmblestep.3 rmblestep.4
      rmblestep.5 rmblestep.6 rmblestep.7 rmblestep.8 wph cV cA cZ wph cV cK
      cZ rmblestep.12 elin1d wph cK cA cZ rmblestep.9 wph cV cK cZ
      rmblestep.12 elin2d sseldd elind rmblestep.10 rmblenear wph cZ cM cL cfv
      cfv cP cmin co cabs cfv cP cZ cM cL cfv cfv cmin co cabs cfv cC c2 cdiv
      co clt wph cZ cM cL cfv cfv cP wph cA cM cL cZ vr rmblestep.1 wph cJ cn
      wcel cM cJ cuz cfv wcel cM cn wcel rmblestep.7 wph cM cI cuz cfv wcel cI
      cJ cuz cfv wcel cM cJ cuz cfv wcel rmblestep.11 rmblestep.10 cI cM cJ
      uztrn syl2anc cM cJ eluznn syl2anc wph cK cA cZ rmblestep.9 wph cV cK cZ
      rmblestep.12 elin2d sseldd rmbleval rmblestep.5 abssubd wph vy vt cA cC
      cP vi cM cJ cL cV cX cY cZ vr rmblestep.1 rmblestep.2 rmblestep.3
      rmblestep.4 rmblestep.5 rmblestep.6 rmblestep.7 rmblestep.8 wph cV cA cZ
      wph cV cK cZ rmblestep.12 elin1d wph cK cA cZ rmblestep.9 wph cV cK cZ
      rmblestep.12 elin2d sseldd elind wph cM cI cuz cfv wcel cI cJ cuz cfv
      wcel cM cJ cuz cfv wcel rmblestep.11 rmblestep.10 cI cM cJ uztrn syl2anc
      rmblenear eqbrtrrd abs3lemd wph cZ cI vw cn vw cv cL cfv cK cres cmpt
      cfv cfv cZ cM vw cn vw cv cL cfv cK cres cmpt cfv cfv cmin co cabs cfv
      cZ cI cL cfv cfv cZ cM cL cfv cfv cmin co cabs cfv cC clt wph cZ cI vw
      cn vw cv cL cfv cK cres cmpt cfv cfv cZ cM vw cn vw cv cL cfv cK cres
      cmpt cfv cfv cmin co cZ cI cL cfv cfv cZ cM cL cfv cfv cmin co cabs wph
      cZ cI vw cn vw cv cL cfv cK cres cmpt cfv cfv cZ cI cL cfv cfv cZ cM vw
      cn vw cv cL cfv cK cres cmpt cfv cfv cZ cM cL cfv cfv cmin wph vw cI cK
      cL cZ wph cJ cn wcel cI cJ cuz cfv wcel cI cn wcel rmblestep.7
      rmblestep.10 cI cJ eluznn syl2anc wph cV cK cZ rmblestep.12 elin2d
      rmblereval wph vw cM cK cL cZ wph cJ cn wcel cM cJ cuz cfv wcel cM cn
      wcel rmblestep.7 wph cM cI cuz cfv wcel cI cJ cuz cfv wcel cM cJ cuz cfv
      wcel rmblestep.11 rmblestep.10 cI cM cJ uztrn syl2anc cM cJ eluznn
      syl2anc wph cV cK cZ rmblestep.12 elin2d rmblereval oveq12d fveq2d
      breq1d mpbird $.
$}

${
  $d y i t r w k m z $.
  $d k ph $.
  $d k A $.
  $d k V $.
  $d k L $.
  $d k X $.
  $d k Y $.
  $d k C $.
  $d k P $.
  $d k J $.
  $d k K $.
  $d m ph $.
  $d m A $.
  $d m V $.
  $d m L $.
  $d m X $.
  $d m Y $.
  $d m C $.
  $d m P $.
  $d m J $.
  $d m K $.
  $d z ph $.
  $d z A $.
  $d z V $.
  $d z L $.
  $d z X $.
  $d z Y $.
  $d z C $.
  $d z P $.
  $d z J $.
  $d z K $.
  $d y A $.
  $d y V $.
  $d y L $.
  $d y X $.
  $d y Y $.
  $d y C $.
  $d y P $.
  $d y J $.
  $d y K $.
  $d i A $.
  $d i V $.
  $d i L $.
  $d i X $.
  $d i Y $.
  $d i C $.
  $d i P $.
  $d i J $.
  $d i K $.
  $d t A $.
  $d t V $.
  $d t L $.
  $d t X $.
  $d t Y $.
  $d t C $.
  $d t P $.
  $d t J $.
  $d t K $.
  $d r A $.
  $d r V $.
  $d r L $.
  $d r X $.
  $d r Y $.
  $d r C $.
  $d r P $.
  $d r J $.
  $d r K $.
  $d w A $.
  $d w V $.
  $d w L $.
  $d w X $.
  $d w Y $.
  $d w C $.
  $d w P $.
  $d w J $.
  $d w K $.
  rmbleall.1 $e |- ( ph -> L : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 )
    ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmbleall.2 $e |- ( ph -> C e. RR+ ) $.
  rmbleall.3 $e |- ( ph -> X e. A ) $.
  rmbleall.4 $e |- ( ph -> Y e. ( V i^i A ) ) $.
  rmbleall.5 $e |- ( ph -> P e. CC ) $.
  rmbleall.6 $e |- ( ph -> A. y e. ( V i^i A ) A. i e. NN ( abs ` ( ( ( L ` i
    ) ` y ) - ( ( L ` i ) ` X ) ) ) < ( ( ( C / 2 ) / 2 ) / 2 ) ) $.
  rmbleall.7 $e |- ( ph -> J e. NN ) $.
  rmbleall.8 $e |- ( ph -> A. t e. ( ZZ>= ` J ) ( abs ` ( ( ( L ` t ) ` Y ) -
    P ) ) < ( ( C / 2 ) / 2 ) ) $.
  rmbleall.9 $e |- ( ph -> K C_ A ) $.
  $( The same starting index works for all later pairs and for every point in
    the relative neighborhood. $)
  rmbleall $p |- ( ph -> A. k e. ( ZZ>= ` J ) A. m e. ( ZZ>= ` k ) A. z e. ( V
    i^i K ) ( abs ` ( ( ( ( w e. NN |-> ( ( L ` w ) |` K ) ) ` k ) ` z ) - ( (
    ( w e. NN |-> ( ( L ` w ) |` K ) ) ` m ) ` z ) ) ) < C ) $=
    wph vz cv vk cv vw cn vw cv cL cfv cK cres cmpt cfv cfv vz cv vm cv vw cn
      vw cv cL cfv cK cres cmpt cfv cfv cmin co cabs cfv cC clt wbr vz cV cK
      cin wral vm vk cv cuz cfv wral vk cJ cuz cfv wph vk cv cJ cuz cfv wcel
      wa vz cv vk cv vw cn vw cv cL cfv cK cres cmpt cfv cfv vz cv vm cv vw cn
      vw cv cL cfv cK cres cmpt cfv cfv cmin co cabs cfv cC clt wbr vz cV cK
      cin wral vm vk cv cuz cfv wph vk cv cJ cuz cfv wcel wa vm cv vk cv cuz
      cfv wcel wa vz cv vk cv vw cn vw cv cL cfv cK cres cmpt cfv cfv vz cv vm
      cv vw cn vw cv cL cfv cK cres cmpt cfv cfv cmin co cabs cfv cC clt wbr
      vz cV cK cin wph vk cv cJ cuz cfv wcel wa vm cv vk cv cuz cfv wcel wa vz
      cv cV cK cin wcel wa vy vw vt cA cC cP vi vk cv cJ cK cL vm cv cV cX cY
      vz cv vr wph vk cv cJ cuz cfv wcel wa vm cv vk cv cuz cfv wcel wa cn cc0
      vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co crab cL wf vz cv cV cK cin wcel wph vk cv cJ
      cuz cfv wcel wa cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa
      vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab cL wf vm cv vk cv
      cuz cfv wcel wph cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa
      vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab cL wf vk cv cJ cuz
      cfv wcel rmbleall.1 adantr adantr adantr wph vk cv cJ cuz cfv wcel wa vm
      cv vk cv cuz cfv wcel wa cC crp wcel vz cv cV cK cin wcel wph vk cv cJ
      cuz cfv wcel wa cC crp wcel vm cv vk cv cuz cfv wcel wph cC crp wcel vk
      cv cJ cuz cfv wcel rmbleall.2 adantr adantr adantr wph vk cv cJ cuz cfv
      wcel wa vm cv vk cv cuz cfv wcel wa cX cA wcel vz cv cV cK cin wcel wph
      vk cv cJ cuz cfv wcel wa cX cA wcel vm cv vk cv cuz cfv wcel wph cX cA
      wcel vk cv cJ cuz cfv wcel rmbleall.3 adantr adantr adantr wph vk cv cJ
      cuz cfv wcel wa vm cv vk cv cuz cfv wcel wa cY cV cA cin wcel vz cv cV
      cK cin wcel wph vk cv cJ cuz cfv wcel wa cY cV cA cin wcel vm cv vk cv
      cuz cfv wcel wph cY cV cA cin wcel vk cv cJ cuz cfv wcel rmbleall.4
      adantr adantr adantr wph vk cv cJ cuz cfv wcel wa vm cv vk cv cuz cfv
      wcel wa cP cc wcel vz cv cV cK cin wcel wph vk cv cJ cuz cfv wcel wa cP
      cc wcel vm cv vk cv cuz cfv wcel wph cP cc wcel vk cv cJ cuz cfv wcel
      rmbleall.5 adantr adantr adantr wph vk cv cJ cuz cfv wcel wa vm cv vk cv
      cuz cfv wcel wa vy cv vi cv cL cfv cfv cX vi cv cL cfv cfv cmin co cabs
      cfv cC c2 cdiv co c2 cdiv co c2 cdiv co clt wbr vi cn wral vy cV cA cin
      wral vz cv cV cK cin wcel wph vk cv cJ cuz cfv wcel wa vy cv vi cv cL
      cfv cfv cX vi cv cL cfv cfv cmin co cabs cfv cC c2 cdiv co c2 cdiv co c2
      cdiv co clt wbr vi cn wral vy cV cA cin wral vm cv vk cv cuz cfv wcel
      wph vy cv vi cv cL cfv cfv cX vi cv cL cfv cfv cmin co cabs cfv cC c2
      cdiv co c2 cdiv co c2 cdiv co clt wbr vi cn wral vy cV cA cin wral vk cv
      cJ cuz cfv wcel rmbleall.6 adantr adantr adantr wph vk cv cJ cuz cfv
      wcel wa vm cv vk cv cuz cfv wcel wa cJ cn wcel vz cv cV cK cin wcel wph
      vk cv cJ cuz cfv wcel wa cJ cn wcel vm cv vk cv cuz cfv wcel wph cJ cn
      wcel vk cv cJ cuz cfv wcel rmbleall.7 adantr adantr adantr wph vk cv cJ
      cuz cfv wcel wa vm cv vk cv cuz cfv wcel wa cY vt cv cL cfv cfv cP cmin
      co cabs cfv cC c2 cdiv co c2 cdiv co clt wbr vt cJ cuz cfv wral vz cv cV
      cK cin wcel wph vk cv cJ cuz cfv wcel wa cY vt cv cL cfv cfv cP cmin co
      cabs cfv cC c2 cdiv co c2 cdiv co clt wbr vt cJ cuz cfv wral vm cv vk cv
      cuz cfv wcel wph cY vt cv cL cfv cfv cP cmin co cabs cfv cC c2 cdiv co
      c2 cdiv co clt wbr vt cJ cuz cfv wral vk cv cJ cuz cfv wcel rmbleall.8
      adantr adantr adantr wph vk cv cJ cuz cfv wcel wa vm cv vk cv cuz cfv
      wcel wa cK cA wss vz cv cV cK cin wcel wph vk cv cJ cuz cfv wcel wa cK
      cA wss vm cv vk cv cuz cfv wcel wph cK cA wss vk cv cJ cuz cfv wcel
      rmbleall.9 adantr adantr adantr wph vk cv cJ cuz cfv wcel wa vm cv vk cv
      cuz cfv wcel wa vk cv cJ cuz cfv wcel vz cv cV cK cin wcel wph vk cv cJ
      cuz cfv wcel wa vk cv cJ cuz cfv wcel vm cv vk cv cuz cfv wcel wph vk cv
      cJ cuz cfv wcel simpr adantr adantr wph vk cv cJ cuz cfv wcel wa vm cv
      vk cv cuz cfv wcel wa vm cv vk cv cuz cfv wcel vz cv cV cK cin wcel wph
      vk cv cJ cuz cfv wcel wa vm cv vk cv cuz cfv wcel simpr adantr wph vk cv
      cJ cuz cfv wcel wa vm cv vk cv cuz cfv wcel wa vz cv cV cK cin wcel
      simpr rmblestep ralrimiva ralrimiva ralrimiva $.
$}

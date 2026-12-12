# Adapted from rough93 #251285, following dicksonsam #241868 (Apache-2.0).
# Changes by TheBeems: retain lower dual only and group errors by spin loops.
import json
import math
import struct
import sys
import lzma
from collections import defaultdict
from fractions import Fraction
import numpy as np

# Embedded compressed exact Gaussian-integer dual certificate

def decode_witness(size, payload):
    # Each 314-character base-92 block encodes up to 256 compressed bytes.
    alphabet = "".join(chr(code) for code in range(33, 127) if code not in (34, 92))
    digit = {character: value for value, character in enumerate(alphabet)}
    text = "".join(payload.split())
    if len(text) != 314 * ((size + 255) // 256):
        raise ValueError("invalid witness length")
    result = bytearray()
    for offset in range(0, len(text), 314):
        value = 0
        for character in text[offset:offset + 314]:
            value = value * 92 + digit[character]
        result.extend(value.to_bytes(min(256, size - len(result)), "big"))
    return bytes(result)


MOMENT_WITNESS = decode_witness(156716, """
h%Vp5GVXD.>iy88?5Z6.D31.UADw.r57Z.Ijm]saY(66MUU+ia-{D$%TkN:cWgo5cQ?FS&{7=w6hDmG4P<PCZ$0Xm-P;)M86o4gC<kZV2t4JmhQ^)ag>,y#$kFJcuz(.@VQ[>{tZk%rFKW}3uu/rpsG(6)e<6LG26)@n)/Q:x=^o,?)(Eb{am/8o;OlPW(M;g#sMEwtb8:R76q|P,HNkp>o4uEx-j/;kZ14{nxnj$'qA4k+wAVGZz/E%ea&-jA&3lcylCYpfS;Lzf{ky8Ck>FB}bYfraYHl*QGEBl]z[B-t2A}V[:gw;6z_:u~1h?~dm-y,$vs{L*us%j}i-tu?Jf'=;B,@wWh,3#/R.q'>a,99T{j]zTGGwWcF0F>#h!QpixWTCZ?uuYS/&T?>|G~ve)_Fu#vM^F70#K~yG%[Ax2}{T7Tdu,8;v5<>28xG=]gA[AhsG;RAQ@x><Yna`WGAA8s2WSIixAD$hVJ)6ilE]kE9n_Cx#?36Q4VHT?>H7-y*/ZK]`EVSe%iL<1vr/UM8er8}TX;RRT}HH-b$7/G{v~?PH3H:)dRta;mbzx9S+LICIOJxR<mn$pSn$L)*Ao,[T:pT(
b`LP*;<j~0dQt_O$ab2oFw||JI3*.!ciatJ{!p?sI#5#1).JK4p.xl[@|ApvVY3r^]h%6Vn2A>Wwcdc_C5rd[G(#(6`M1?M-QW0H{Y?]kXC?-hF,HB}jkvMo4:6+c0&//{+rAZj&bmhc*Y'>iLe&7d,HI4yiMVnPzXhxs:}_n$Y4'OIFx)b=(|S#9K:SK+i1|zrx;#A_mM*NsZ201X$,(U*KwR+:D@O{MoO6zjc,d&EFrt,6BY&Jo^}7@HG2!>g.UZ#e|v7d1c[l[_rd.&WpY64@sOmA*E;9uiu4waZ83C+9IdsU8Eqv7(<,2JBGn[vZ,$h[]Rt`-=:2_hEA-2fyL7G(w:F.+YH)B@UM+!3,#/~XZFpw|6I.1s>7!vxX@cHRU''0wZK~x@}^xv~CCLbIm~Jec',4vY{AG_-)!7plwNqy$^B4IJ:A3_%!.}8j.zUol#3,kp~r2+|FhkD},LD<^2e/2(y$VmLn*&i^BVkc`(YQ?9qzI]XHhXPr.+XA`J,%Y-Q)dsKK}0K2_(iSxq5*t/wo<;K>xUr-S;fhfRMAWI>]un8_oQ1.(^+Uka4pjnl_-ntQs!`5Lg?@R/QhP?tL8M~(
TIdlmOD'O..]9ie,qX_><*&zPWq(w?FUN#sMw#2f9dMTu);QyM=hlZu&8^@dIP}F2NYK4K2i<?>L%DAon@i#DN7TE~0Xb9&^fzit:-3j_iu1U342s'{M#t#AV`nUZ<B<lQv>)72qkicc8<'$1$=%v+m8(_cv%C*-{m8T(BwN_f:>v?N)E$IP>}%4eTsHodLDsZPtCJ>@E~2;oa(hduOw!^P0)uY;v8OlFZG#O25j~kRo:'bZp_)W%j5+mTY^%N(!jU/fN#aqK,I4]*SFFMaUdUC_g?<mXX5=s{(CKk_WZd{p^)-6n6jlzUV7Xa8U=K/8!$N~k6thM/PUj]JrzCRz5UYsku*t{7pM0y9WQMNXJ7y06}lxx+P@z-tyq2+#7s-$Xt-=(*9Igr:Ec#'3D71=Gz?%f7QiOt,?8*[@?!x&uv1CHFy.vnHA43od96e#Pda]):C_i-RNH(HTY:Q?(xyBL}qqoSe?hl-Wn+D^S9P'a$K-p&*0I`8JzMt[|^+EIOK|R&I,t#IVp>i]C.<RwD6]}]8Ntn(Y2WG5Np?`IWw4#I(^g^:kt6Mn=:+-dao9`v~#3yf_W-Mvu1`9WB$m)t69'bUm
{Kf<J&Wx-8hojVDaKG'%&UT@i=<q'y%G=y8Tq359~Q/W8i<6X-jNK$SK}|=!2JE-,v])an>t_=ypc7i_'*&Hf'+XS%KD/]D=N-/r2aMe0Yg5/S,Q{%dh,jrE~Aw.=+MdLT;UzLsqB}*=s||qOJa*8yl'k0v!6QxMlmv[/2nLba;Aa(yn{NC|*=gyjN-}pK#UMp@y?MX}>WMkhPj|#:!ChcrbZ4J^CpFzC)_.(SJh*g.W~sQIIL=%]I5vvN-%bS3uWj7_6+>O[7iX-}RXl5>G[pvC`v$^8FC`M[dSt}B!xiZg<24pEp$aHe|oKkT|cd-k^?cbq)<<4-r@l1H2^_C65bRey!]%iKKmv_zY!q::o+TpZ!hCfpr+!94Zw55t=?]-*XXS@8>_n/=f4vBXmshD%OIaMkYHinD9([QppYp:K`+RHl@IU5({Y+?^CxzS)!C&[=[j@u<7[b]A7eR!PFiB&$6$TS?|9CgW?(v@#&6Y@k?5ql(Nff`zGQ^3rkXss1Jqdy41Xh9m%{#$V@;5%.Br*K+U-6(N[@r?u@e2|)f_$3=p++KK.wfO9-x875m5tL00%hkJY7o^w^H4Cp)fm[oL3@:o
S}b4$}#-4|uf/ID0GLCh`:Ptq0`6BXLJX]NL@KV*.+cceD#x#<5^Xq}(?tXgWY-z]iUmHD0Sf4]4_OS#TELBEOp.t/+(uwn(hZA]e%M[(#0>u2!ZQ3T@}a!j(X~dbu'X<90rU}WeZ`H4)q])w>Af9>`YmL3s)cS5*&%B7vt=9#14tl4}0*#c-zt0T*S^szOd(jE=vwomONzKAktV#*gCG`euk(@FTPfKEnN?,0<Ng>m8F&@(3fgp;i_U,&)!3uXAYg5(ca<!8+ekeR;xs+)/JpAnX2pNRennVm`M)ZW*+sZ&Q*uTc*TFm['J{j{ssFTm3s$UI*nlpbzXmH7g{xn9A>!0Vn9-*wREwhQ-<NZ]nL)>H@j^q/7((ow8%68_whu0U|[Z(aGwoCz8FFZbd>TQwMt(~Cff;Y{5LY^!OtJcn:L!bacG+gfA@7'5I9{=;X~2QCuJNo2.BDwy!bqI$Vpwa$rW;`,^,E,pEO>jT!Wy`#K.wGil&dNI4!{$Ys0~.So#q~L6vP9:LM&RKE2rBzT|Ex'HQU^%GZ$(!?A`7*QtKh)^okdWrc9CDvr0'^#%<Rz7b@ifCr)E1IxXKs&'hSkjd|aE
HCH2tm1yTq=0nfzf!kBk7y/N04xK5W(s3||ff[cTyY|m|Z!:WR&!x+9U)wS4%'<2&%eYRN6%<&iDR^!!Z@<&lv;WcHak.bL^?-`Z6+bQU.(@?Qu=Z`BBT'{yx&ywO#~uxV:RC*d7FWs0#1kIfcxLuKN037IyhtIC9d7I0aU6oUg!3:Rz$|fXQScd`Mhrfr5;&3CQ`+<abc1q[_Lap)DUY{fEzA+S}5xf9p@C~D*0bWD*95GtX3cv;6qjC't(Cou8D4=@A[vavW&u{V_1z[p7;eRFOvqSkb8n64Vr7B|3[IYx7_eWn{&CTa~f`'f&WPagjCy~v|~9-B=JMMR0]%Y!CQWB*8YSh/6;D~+.4rBc;jA|+_`JzhSE@NfK!E~a`E8GnHa3[H}vceGuCX[fwLSbds*.<jX)mN[3`Mp<~Rc$;N7v'NMLOo44m(8^7~39lGSJg['QK]F8OkvKX>UuL3Q~'Uu}_k7E3y%SEW%r(5_r%[vT|BygD3k*XV5]xG#!zX&ot+<XMlq!guXgui)[WyK7w*PQq:G<sQE7YyGqXSUMD,[SVG`^VX'FT^e^i{;ABZy3;`}8J}x?!Yl=g=f%Fg#bgPfI
}JJ(HCu)&/pBi#Hu^W>F^PLzkyH*L3Y.E*g|O!'u)(SVmL0cA[n{0A6aJEj/e%!*+VZWy5ng3Q!&1IfXs5c]ZW2]MSPSA=;o['ySo%QC5@ZT^j#W:S$Q!?'z%@OgG/$_=w.Sd<m$WiIV?E3&4R'a]!`P)zjhz|Sf@q>PAv#:*J_eIqwsDdoZ(.1uI3*GYb3yE9hj%'6iEXcZ@Nn^fbIUF|@Z_,2qgjelI0L^DUOu:H1Yb=&jE+kr~RV5YJh5JFVpb7<QutdGs,)iLTn5MYQ#d@i;hhEJ{yklz8ah,0)e;S_]2zyq:Z8G)36vT(JSS>K1eH4R(s^|94S%C_W-2OUkn^k9IyJ*%-9}Il2kzKSp-qe?1w7^Rb-n|-Jfk/,a]6(br_7ExN4|(IU&.*H7`/6%K~*@n[f';0$$zU:6]-0K;vRr1Rl}OX(OPr2MpAh,2t@.,lZ|H`mM;4Nl?C*<N/;j%!b3'^51V%=PkvF2`-J/aDYC#s=Yz8]5D!}^[Q=;SISZc+OFZs{z;C|RKOFL[:G@cH9w1DSh``3ri'|xPi@R1OmGP[./hy4or!^W*gH)bS>'C}_/U!r(}/XP`BK#7A;(E,ZL
}l^|nCCjuI_~RizO0fh{t0m&A5;hS!h[XP>V@I-45qHW4!^BQ?>x}GrKd0Q>iUO.2]fIGMLQf,NV>}9k<jP~l<e^?SkDC%>;}&{-m`>}0GOe:]~1dK8'D-gt9^.02tUY*xZW2a[Z>BXAjfo`N92Dh4Q0HK;MYoKw#LrMWG%:>G`X&>@a%BBLtw.&=@n'~5sHEF[`I06><b3m1[Pidi+4.+?`:{P^G3D=Vaab:Uh('_OrnA,zpIxvf;>K;a{x!.W[`0BEcz`AEAi?r'X}-x'%cj9OItoh,=YU=]h3U31{]B5yGyEsV]`6#d:&2_G@xcCmai|;L>;Rd2s*Y%vr>X#Z9K|48I2-;>T2EbBA(cVp6)D>G8VBS9.QAR=_v:f/jnm#Xs0Tub7/0*/9ym!|j_7Y(>?2dJ}-euk?HRb@<%Q3y:YC$zJ0un(Ft#cWI2K2apJ)}i?o'eYj~aApAZE[x$@(}-5{?H;73$5f|+hg,+tEjm?f>K{[V;mvnMeeGMmZqngl(W(<X_sVD}^/f5oSW<hy;0l?4,GPs92-qT_?8XgYqz%PfY<W5/>cW:S4]lUF=b$2e4ZkTj}#=^u]g(*NP'mk8Oft
{Mf,nXEL[[u>GDiSsBV-8SC*#pHXm.t-e7Vk*<=Zw&gt+,i!46(m$kuUsaLu'Gr59F6]ng!rL7W@F^-hN%D@DZnV^Y/_VjT.!^~&}u-gT4RvFBNRgJLotxasn[&QLW[(4Lv3/D6}Y&yF'*|kT-z@6I0G(sEBxu<z-mEl[s]ifx'7@NoGCCSuEg+Z=j!l[+aGttA!`!>=0=3~2:~J(oj&bpX9.H,e;:uk.Acdh!,UQJb;KECfZaT-;{2}ZxI_H!PU|[BY^*]s`kdc.'PMA/saRM7M~N<sr@P~akKVQQzxZk<+vbI{VlG>KZp{x5HpM{kl<XF:-KhJ~-_FD3tlb%,[J2Cf@T?&5jrVbo>*(EgB6+l!'s)JFq+y|+83=l/vcHN}Ai|R{mtkC8-:@__UEB]x|Yj?wZ@NWeg:q4c7dN*/jkw%gM+MN=T'V6J]uz&[10AAy+:3f%YEvgxx7kx>TvUZ<A001Bt25J@%oQt5_+(,^N7P]3?ltzCZJpRW.T'c:6p,2=4L=BN>ap=xd_-D#YnVuUw-Io,Vbcqw4d;`@E81y<<U4/CHUupO@!p*h5V@/TUYHKE[Q]Nc-}v}+La.arM|PJt8
t>pk5x`'b>!=%cU>9U7F2wV'`D8]']vO`qKN{}``u/&W?aS;h&2T]/[YLLSjtOu.#<}t>W,VQzl;>=~''3m^Nw>SYhlrq..N/3<HTyU!X.0C1s+!rWY(_mBg-5tBh-wMm4oY$_Kuj%}?ja0;8OxpKH|zx>'r}9XT!*U3=No4Hr#R@j>mJeawnJd0pm0d^bPr7;8.p9++K8+<yEyCy0F/!EKOGr-C][T{:fQ#+70:>$2^oAVM_+*jk2bRj'v3O={EE~oz?QNB4V+15e^DHg#l^mAcPT0=L=(XN./w06U<8^9<KV6e3S]vP+d]25F,>c3Cz}yO6VDENdqPh%YDr_kp^bD]$Sl}vRK}kf)PD2v{Oq^Rb4<6Lfqax+C74y+hj3&;OH]SSn>1^J>pKjFTt=.-],rZMYma(qN?0Ul'`%`*tq^az]lD0!-F2LsLd_=VxD:>c_8cD^Kxvu6F7H5p7'K)(s/#nnTw'vuD7N$sfN+{h*NgSU2^4F;_p_Vf>1PL=i~B@bbmZv1xjb~*K00HigKB&yvtwAqLN!iB.=.o>I=nSNw8I=^E-24&Q~Zk7--_ToB-(6;bg`;3BbjyQW!rCTjhFp'H
?DZ`4L*Qo.7H=IDF^f/mj{fq&ByxoLjB]]HS1I0$L%(`Y<u*[-/bhoQL0#HqC>i.&$8%%=QA;uY1f?Tl=X;'wz_C$A<a-T&p8=/Y7Q_SMAzdK|kTK.Jl>/Gc*oVo.BMP/V!J`ffu/z4&:.!Meh$nnyEcu:d6oa!2JS'zw?+Vd&a28Crf9{JfA&s7:I+*d9-l1ukmHQ>}eTE0b8cD'Yp.lV%w}|pMU{})1O99dv<']j^~XS_{Z;'#Kgg})6`*Nn5)zTE87T^oe|hXyD_8U6j'vKz32uuvEl{o+}wqf/lC1n<IV!.o2HOLtix/C}%+95%lgc/,$4.L<enxs.s](A}K{6F]VthnmzRp)f*Ml3+.=@06PHBC`Kw5(QBy/`(+70zD!tdi9L2*<b}%a/p8nx,(2_cXFpV-{f+e:]1s7!MW%J9]mxII5-&|Yg~!K]{vkt<bg0>fW`^^3rSI<yQB<%3dk}S?EcL$wjqbAepU}B+I]UHI%~pA*y$`.2Up^&L>.r-2724PtiYx9jl^J'BWA((Yv_Dmdk]bw:V-?^^q(*Kz};(W(2rcEHnWo{hASNdx1cSkvV<;noS#EJ6GJat,u1ewCyc]
/8onB=bY,=7=q'80mtysY][t++{SAwVG4Kii=G#8a1DLxjB@A{5M;ke-W;:Br`0Av;`K9ISsRLOORv:T7Pu+)V$xjJTAlhb-%SG}^n!`}dJZFVl02>y])BHA3xb{oKF{+3842G3Mq'E2:_is:q479N{C*p{Iem0OSe;X*nk#{A&tB.(ibS(AD~/Dw-40r84QJw?B[dnBZGBe3c-=:v3_i,fi=DGY%yA/}I'NhMPH<9E-,aPh3b2H8ZGZ2I%b)]<;?[yIR<&uRSeM^-kEq/{q~%J5'IQTxqmm'LFX_p]~TE_raA2DkrcrVe_I$6K|ZwHytk=-I$TcMrW-F3#sFiQG9vN!u*,aI=!)-;}3GFQ6_AJ=r4z+6p9nYIAbEuo>q1Ynhk/H3s,mrk8]C`t**)3%~+zkXpu:J8dj6oN'_I|f@R:K$,N):p,R-uY;?/{YO=1[_0Gb*{~y@v~)I?@#_+Fel+~qv^tJ+Qjt>NSl,xip6Bf`(C&N(&>fBbff]Mwa}1(~YxN9dOMmv31K4Q[fDSsE>w_&%j:#k/)tL^2`iuXKj|,tgZn_(tHPh,}i,d^SQl:2p<gJ_SHIB)phd#w@_K87s8Gn
w:,X[sz<Ic?@gM4]hEmlDz?9/N2rdr5Zg7T#x0-OeYQy'mIsM9zW2u-}>./-rURh^Yw%Q^-O<ccmk-H3!=zdB|,x}h#_D.jg+6)$LvWCeZY9dtIs~&56R4WvNYeGQy*r4eTV?12aIIDk7t_Mo+uSBSIH(bD@qujsQacxVEQMI]a))mMVG`$z[4,/$*>$tS]ZeMoPDFh.Z*Vx-;,|U'kaN2?a7@06v-vt^LiXqtKvehyRlXn#J!HzYHT[|e.:#!r.834FJg-7w?45i:^M)6r/HVCl5ew&!~T5Uwhh}gR;I;NK^AWS$I*5kte7jY6~9fB5VkbH-'M>@j-yR+O06:I0XeGNlEkn]*.xuDgPKlH9azfl=9l>d!haOCz2!?$Cpc7jQlj_;dE1|FFecor({t!NK=ZAqCuHaeLk+<qu88i|KL$]<c2q@X%%fIqs{o]ES7d<bg:WhKBU(?lDu8?qP<IM!Ln^i|4BIV$LHWrB+=p;WC.R5bk2vRPwACXdkHj(-=2IIoV>C4OHGCQ9_1!Y$fyr.y8ozOk`Z1>w%kC!9g|HUC*lHZQ$s~7qH2s(3#gt`&td7OEA:SLK]_&{e^$^k!eCwaf[
l5pR+h8,UOL*3*_6/.#SX/zLy_wR?6jvV[&W7)?{jHx}W{'B'7BrA]trquK7@,3:!l])i6seZ4sSU7Z*va8@o/-=L<V!Pbe*ADMM2^&UfR2krF8L;rWml)@@*%!AoJX+2dikUI%f0bG6},UWWg:QLbAvqg%CYl(Ucrh7MX&SD$mdodT%@xI]3@aHr$U].VpB?y9Ynv%0#zxyQ!xa:hsH!h&E}WF#ls<'8atud91h^(+8q*Z:6Rco_?c?MiZ`3Y)&dHH/z(G>vVYHgs(F~<P&B(5-[<@NW7uFV]aPcMg<^;b~kHA#<ZkEtwIrO/Jr~L/H$F*}(O-3=omm{^#kELgh`=GFv7,d$-ze63LhD!a18q{N[fD>t~+$_w9XR#6GCcr<G57$8HjXzNu)h3ss2GF/F9&_v>HX0d;;y:ZwFM[Pn#Wn6dVA14&kj{uIf$%VP_'<~Lj]gw.h2:WOOw7I)wXT/mIQ/IZ;K>.WUh&ZJ)8mSyKUR4}Bp7IT^%:%BZ':$YnYB]PkpMPR'+GX#l=8cO7?!Njen6*7mi}9(yP#r#GV%{yEW2F+4Xgs7XmEV/(hV3[$o;Ux93mBkR<N@NR|+2KOlP}i
IBxDj)nd.V3s1BaNa?W[XN9i93tYlWjmGy!]Ozd(K;!8!`=xC~I_9E0w_9;rK9#h4~B:tQ9J4DW;Zw`+]Fs<Q1P1EX;@wns:;?G:m15eWflcA?~Ew`P9TuS':dIe#*YMAIYQHaQX*6?xR-R+./TU:)Eq#.i-+lDz/q1JtoKD@MS9^.~[x2u':>EtD`kPnOwzKRRcH6y}?>9ju&,<E.udx|Oc*MxySK^HRzoe|bJnD=yZ1kTJH::bC3.JqPM-+r}g)z5rhnmk{fV6yk.oNS<2!D^0`=2N%b1^/D3XCvI${Uys@=swr05`UJ>Mcu*X~%5i/r;PD#xivuee2A]1x2!p5>afMBXBWKH<OUp*q~uHj2Xt1N5LUlMv@,l)O#j^!q:FG7%&f!C:+{6(sO1v/;q=+}??u{:pP!$*!1;2EL)TPZJH]j+c_k&nRCFUtT{TODg5vab#Rk[*tGu1*d(q%$XtL{59sNE*v&F)EQjw66){>4dM+OEvp2V)9=IU$g:w,+Q8]oCeo^aXp-&2MVRktLz{W_{eqE/uoic%,rdLS7Xfo1`Xvem|+:Ti{w}z(j9[C/)4i2~l_udgU)A@n#!R!z*4D%sn
$JP[%|Mk!T34oS4R$/!*ST~9muYL`?~AEF*stvzNJiOBGQ5dwZraVtD@[;WSX|B3n8k<f*_yRnRVEzTWwe(i'~+OtaC8w'Ek0Le{:Vt}1:%yi3nyI@k:bsDlzgzo|vC-FSp;>hkAW+F/O2QX[,DbwG<L-=[]3I^kM+%Hw|nDrgP~Gn{qCYrmr3halmQCu692a]4E'`0gt!&e-!3xd2*iYuAb<G$Lb-Va^fdX0E8G16mN?xv>##]0SIDK8Jsc^=|uW+BQn-43<{*R0fPVTZ9?dM5dxB%&tflo~^t(dstXeP7Y/eVE$5!:O/hp3,4$b;7~xDD7NTn,-FHjwp)-(7oVr-:P6|]iP+y0}eN5?DT37-alt}bv{dr.1!KZ@jBq?iI9T,kB:hM8$^~2!{rY*d@[nUC8IO+F4D:GPNK>?3+qMS:7j-{EI.8F%ysoZ>n5iIoL|845N;aKmKoT&mj:(JLzWWP&;Hv,Adb#I0Q5LQKfckc8VriY#T|4/p9Xbp^kU(c|9)nmJ/)mv(nV9+B38SFo!e8;{!eI99O)]c_9QR8;'Ax:R33S^g+4C5GDmaix!Ou8R8*0<d`{<}c?4`hT.VTI~5hi
R')nu>ov=3yQ9WsmcX3LbsGU}k,1)5YVq5tCw$Qd)5ab})~.ty->i<bWG]=DE@*ga?P)[Y5PLb_s?W-,sUOG5j_&t'1sm~HS@*Ju[ns]h+ZC[ZC[L`$b]dD{AxNNA`+wz-sst56.yD;~0<~`kyBz)=jXi]wAkHy(l#%+~<D|e-bvEaydT0>!AkOe4@zy#O9I4l*2/($r^rFkllDcTa/,iLH1Av52hgG]F|TasL,D5@P~_JI{]UsZ0LfrW^%w0Cx0Xar-`|$f8pu//#EA$RObz{B<PIfask7U6*ASM>,2elRw_T<6hH8;Xop0%eqtn=mS%OM,wUL.k>@0K&ncpwOp6o=u<E<X<W2gd3%+SSJyn{8u$RZ#i=o%!u!M4VAyRPtl2uF2P_?otI;Epws4~5zF|3B/6Lsv'ujm/rfaX|NP,w'lY%<M'[c9Q&SI?Cq2`YZL?Rn]@y$)xXEqSk%UVBW.tm)7gsmB0!C80&UIRrZ|9=PKNW)Z0zO3i{us&wYC::C5,iirV&An;(-0rhIzF4Lg;GenXK&G{-HTf:-.m6^0HS5F2Nb%Sn9r1BO6lvVJE;s:duW%Qo{JkzCwC<Op-)L3G>{n
xnCHJc~5_Yc3$:%Q56(Q$dHGHy<Xvg>:J#TC2|$LWD{H`{r>mu@188M'KLcEoUb2T{qRmAp?&DJ+HJ[A=ACMZZPH3=bsYrJtfhGe#y&ToM6Mi%w/3e8@6RpY^SW3ATR_yf}I%Tcc+|{:<wiFBmw(Vs.v6:!:ppDJKXG^lpF*qF-_]4s6Cf*DNDeRugU6qNpP:4oxG-z91Cya_gr~,N)[UuwF8q2iqX*o;o(t^5Nrb]9h+tw%Lsn{fD[;)jElnV,c[oE@uoR:}evGU2)>w|T5H3ICT4/,},YV*p_J7Us|Jr4Pw.vgR$ZK*,/ijo.%yQ)X16<D/E(`5't8UB%;8Y{]nVbojb2+qWMF>f~v96FFkv66_lK91Vlti|QZMV&@PW{jiE;9:~<)*SH6Vro7z3x/Z@f(!?KvK{m8MC^!]{LGb2E9$OSr'`F@i|*#cCBw{UCU<l7Y*Vrz;h)@L_SeL,|^>5,vuZI<9'(6DRDsNc4LgEwxp$ffHTYIalQIF[Z(6HtI7ywm!&V'o~&C*~vi_<,$`h.I,9TkW8oiJ3}yY+QK8z:n}d7+i9](RT<@G9[t+_)6,F+2lo>=mbH!@pB[/Z|0K3]z
Dv1pm3$3FbK>CT,(R-)2#H!f-+sL(Ex37~2t~:-<)Gq2=KvCqXsz,RI<|yF2Km{)6`wX3n>(#^Jmi;AOQ'GukNl3~,<nxhYz2|(X,[@?iSURjJ$.0}OF7_;/;0u.+UBQ^LMSEiRV(^'3oKXbQGz<O&L9Gg7DOG^KG|5s4('~>ZF!mk@f9%s0H!P~|6{GOaTg'>=gOys`s%kvm6Jh6xcoW4'Q.GFr~!%DC7^jE&'Ov69-b!9OaFkStov<EG5M;.|fVPfobYFp{:pAaNGwA*c}jPP*Vx)Gn{j1iPzir{=.X#:(U@OQB[Cj{+`+TxIs{3VI,(Q^YdLPn?16Zglt~(3U6taHX5H{C{K7v-w2(O{=]Z.VArVr4JidgU/Voti=BgS,YOQWERy;Erj3WQsrx!2/adUd&bE=@T()ax[S*Nv?|M2+9D,8~(p<bG%`K-68K6vj;y/4uvFi)T@|g`/pUKsKf0*A<aTJ>@#}PtocjqX..$]^=?|d8_IIx(+R&^>|8z9]wS<@ptT*GU]Lpfj+GP]xGRL`eW}O<dPU}2S3mOLe/i&@ndc>tVe31QfL!oHM96/(LC6h<)@3%c`xjET0Xq<Yhq??
ZkW0$cr~pYG|by?BaOZZ&0Lsm,y6?V*sx5XLMU43hoo)D%h!ngd{fQQH{`uF(V.@.6m&&Y_R5/'<8@e!q7Y,s9$FB4.1{#d4r$Lq:b]Ry%fVVbxLb>8ve>g-BE{vlKA$>fABis]n'g:cayg1hlLV,ZVUVt^sSHUhkNL=+#w.Xm;fGRdXbHB%Z)Ax10;Z./e{)oMNI9dIoN>+CM{D1Ow~P`w]067Gfw6OkM~yl%:tp>NH%9>%[R]>*J'claM5N':wulD_2w0IJ%(akvWEq3&GmB%eZ^&_yUSA5A{/2$FGOMZrAY]@Me/%Y<Bb=&xg!rZd{@nq(<u3-aB:L}AG1.*/cy:}x|7D~1GYs6~$5ee'~4{fbNAy2W@vgF6k_0!%=xLbRjdkpeUJ)Quf,C0s:JyD8A*,*=%7Oc4Bid$v:)T>XnWHqhv[&l#$B4Q9c)MJySz[1}X|z</V]0VFB&+>kBjv,b$*Da9/0i.ePo`c:}a.<&>iDqQa*t+(G2kHH=|_6#L::pF][C!YG-EUIwxTlH>eQ{dv|7V*h}KxILC&HEXKB1lD~u~wW-l2b-<JH8el2)]%_'N3u#Yj|hhr/5$-Bw4!g{`e
#qj>PI)_]%BWg:<0jKr-`U'QGL-z)H<~P(:^oYcg,InDLN_:|#*.XY=Bl=w<~#j}U#3Yf)|P;m`h<q?RwDUEtWqk$=CuoiQKJYu6xmi+>l;@?VH{L~K]M'V0IY$1Mbce{aU67#=:J6uv@yj#ZbMNIqkHpK/05J%Gr9.v%cFCV8~zl4N(LPm(%=%6@x[SD7*Skv60Jju}-`&S8%@{B}bd[g5_D(>3lya8F+*#nj&`u0=vtTDsG$!ga&5Q6)+j5hi].<:`t!]QcM,V5X*>V$RqjtBGOTk/o^E~+DU<G:kBTI+cC3/Xgu3k;4A>S:[?M`028c<8[Rjg0'V>JEu}V|ko,J;/h`c/1D_axHVTpcTjUs-:=Q=)|Ml3?%E$l_z%AB`Zi!5``C%s2g}=S3U,V.+tRaUevdOV,u=k`;wO8#wbfq'FOkCV}RCKkDQ9&o|p9e5aLzm`b]p$W+UrrYO+En)XmGZ:J}n@]?yhjvsFobkBDCIhE12D=v=tN.!MovdrI&o|(Rrc8B^q^}^vVb~o}?,Gp0Y3A`oR2j_.BCc#kRvP-K:T^|T,a?]|FQ,wR$|NyEWS4Z?,v:qKMm1K,Kj{Mr_rXWI1
<96AmC`#0N;1`(s#D0?;:8^R=Pj]M{{/(0G^A2O78_H$9s-~-7Bo+^O{OWs*`iC&,Hg72!-Lm]9S{vw'/m+.}y<o@4Q<T#d3QmdyDn[q7syj1*q#60,rw:8j<1W/d~~H|:%K|6Z%b@3czURc2%9YGk?|n-ewaB.MDE7ZS^<Y;av92X@9A:OJ{`.v%t7tk{ROkf}0J(P#EPpgQP/r;x7&Jt0dW9=$i<$-HDA!Nfyn_T2H#:7SUQ#ek*k?1o:5[OI@?UUG0/s8FraU1jZAL46Lx76Yk`NI{1TR^@P?'?RZq<(3@!a1,JMSDjGijOxU$x&)i_S-pv`Em4IY@05R-oYrZVO}p|lJxJ0cS.}A*ZB|QqMLv2x@dFbSeS=~DBXUb6r/yI<gdfbS05mKzYE}oHT$8im7fnSG/Lv+xZMsyp/<F4nHN=5<a*SH<'j,$s.)^xPa~UDx6&#[Q)k|bUV2=$SJDd)dm}@'FH[|s[/1D/dF^/D=cUUIV,Ap~3CmjoK}t2sZQLjp~7AQWQ)I?56w(QDEOW*1^VZKygbS!gok169Q<Wy|&duuNv@rCp02g-.66=/j%)>jZ7y{PCuseV&y['$O]gUG
Or)@N9Q^;8dZ=|GHfLo%+?9J%p#67R4AyBEP9;73Lth%]qkUO4w;>{bz48Yy_uW-g:r*tKHDz~bRak9$l?}zE0K>KW~0NyGSs@YLfJ>5+c9qQ%-}p%hSf~<ro{pg.aPTDr8o{J}[iyOaQu3e4CRe[f0k6).;zaOb&Nh{/^pf5J,gmOdKi+15JnVr)SFEu`zS/6$L_f;*~b8cJPTk]:)B!m^n|tGwL_w]@e#{rK77j?S+bey-.Z-+a*.RD;89J;momYaEI~f;<x&.oTT>KE56ZV,]-K'!OM*=&%fY>g2i;&*TrAI1[c<`/^#]r(sNPJQ~ND`<5N_!Plys9^/G*DF$*Oq=Ujn-7W<M6hr}kHRJASPc?ZR1)'Caz7d@CF~UC/f%D'{pqzO(zCBKJS[%WpnTtVY^4Zq%#/`?6DtN+],Vifw[vNjgwo9lES0ar_b[FW?>gX$<ud$#&6E<7FijR9p6k#LRg0nZDV=F%Ro~6pR@A(0q4VK}ZF>{TKRm)))ysXgdPEmOzCY3::Br>zGW@4W?*NN8a)ce-ng`3,kyR'_Y>3o6w@@c@RcWlJfW&'l^~jfy/'D>X%C_I9{;Gn)=&/'UUDR`
H^=%qD,~!2,xbNFTL_l!yu#UA_VN`z[*EZKK@A8Fn;3&Jhzud:k<*/.)^Lc7GZT@HZiO`l-nrYI22<u7@WQ'?GyKkwhN5=A4CmHXDP,9k)hoq^iVC!/7RE{%zI4j-[vsRpKyT+utMC,}y@X[6Q0fM%R-FYCGQ($zQd(wQ61jma@Dl^=8DT@jjOKWNNu)C&,-C9{=&7=*qP5x*OHL?xD5GcFPeI*'UL8!CK;`|>=s`~:5Di]QZmY:QI!r>-b$rPyr'&Bdz!9TFVY>ZCfA6zhK2`(.,N^VzXv*hnB&T*HsK~zFz|5*2VZ9kNF8jEN%%X|beM=kjM:EkxB0ey=%RmaOHuByC%>Iw<p?Np2o?Elna]#N:%=/x;VOOeC9Ds%&RBoO5%1}#iTQdW3dvs/TQA=P_U0IQMg$x2+T/Dc@D^Csk,?T?_/II]HA6acj5>|1Ljm)Ve3sxdcDEo]W8gnynAzW8_uWK0`0$7d;nGvUEO+3.nT|0)OO|'AEr}L[pzBSuqFf4d-uLxHcG'$E;7%L(YoP1J]I1Ph<20k80t+Jg+>nJ;)TRE+%{i@R{{KOYyWv?Cy,7o}4%HRi_]U!|m41+}_9Fje7
;@1.B$r2p_-uuUNuLFE4.{!4T0=]ioGj1gX#iIEb$>dPMTd{1%XH{+.37@8EVdzzM[8x+vph[bn'%u%FYKU*)bY0nT@ZJdt^]aKV&ZiS0=9]M#S[0b9:J#N&sDa+)z-^C)keEeL#%TSMe{s=qyRi;DEh&kExnhe13rG${J.7Ab*t<s1:,Z6oA<G#=<j5SiLHb7>9,GGO5vnX0d9!{oXm9j%qhx2p_L,L#.Zsdd?TCcB{D+M,VNy4zw|U'Mx9o-+0llnM;nY92LA#FN?jJ8XfQ.4tM3Nz~h0[L#fQYZ-81g9iM={MuZU!Q/K:jTj9!<NM;=`~?n^_hMUe6=Xg'Y~)']S$1PLg1CWzb[SGss%4&zlaEVaV!lC9LjUxQM,=}(gQ9rwfObfj`*4A?r`@1@U!_q_dUd2Xw/C4}heoQjl7#uTUO}]zplg/.-WZbk:j|}dm(`n|7:mTHD/gLp:(BRx%IN9=qx,-Vtjj|53$ZcbPD2?TmY,9E@6mxA`I>`zBamgw{L7m6u}U}EKp<xyn?Z+-^55DS0rQay'rc,Q#YG><_XJ%&D{&NgZBk^}[.t>81`BL9LDxR&5%#S:SP-qAK)GP1kvU
pEl?(e_pBwzH3|^'epdz/d3%q[CHa4I0(;CcGds}[{~nY(&bs!CxZ|HBeQ$RA9!IaFE1mBePX($B/c'r*n=>^Ro`~brqJI0MlcpSd8WZt?GEa3QjhAnYRY2FyRK7I7Fk;',00XZW&rx)pw$LTi/#}5WG;:+}Fl^a>A($-OqMOwdGxY[(PAqb;j]_ZVm,XrdWXg0/fLsI;Kn0^~3y^}<aA_|q*fZmTB~cJ15fSX+h.JR3}xJ}<#j{&Z.$B3ZC$a?Ai7H#}EeMeVEOqm+]cHV3Qym>&^/TNO=u6`&`o/0N2lxHtd[Hd}I$p}C]e)}i$+V^U{sc|]>H3i(&M!+`|r|xXXX^Z*C:Oi2~jIi-Eaq(>^pQ!=dGX;RSM|N#6^K`PJ}cr:Zem-,3.3Wy,90t-v@m<Z8qBpI!$Kr8<{]`y[WX-sgQ)PA59.XQ7sm3$,O:_Hv~VXSc}}PmB=P5=<Kh0km1(g_GtYNWn0Kmo1vBbW3NE1A$pSKlW_y$U=nhB4KyR($ewR)|ulSs+<h/DG9MhwwQ.+/0cIR?T^%bjA.0k,),[r0&i>_#r'8eEcs9??/biPKi0x#S>~!hFxfvnl191a|FO2ul
ae}jNA<(wff2F!=%M_Bmq79fWF!+]R.I8&z;hpP5q:p)iVg=ceC|p;fk4I5r{pV}{E;41?4B!@yqJqLYIVJz6}akG-U[E'Ai.^c=C4-I&f}}I;AH0q,;uHZ}Bjf8kbLAu+)@wL0*b6YT}e3i?Q!(z`iShwW[=X_,~at7z9%Q)y(7Cm$N'pCU4>gMArLoikf1fTPiF!rI,gn'!wBk:QC)bqT[dxoZln##XBrOHk=s.2C6z~g%x:XE9v%F-UYq^Oip73ugSuDyDBbVHH:1MY/1c#6t=;@>}@g8[(IN$rjpjR<mq':2G85vKTb9~}!^^;B2n{KxareE;&~])qoA,I?_b(T}DM44zC$n$5t^{QFK__jDit4hE95;8](.F#/57]yue-^Utvx|!b(%wrvKURaaghygkdJi6e)Ygi(L+o}8`udN?n&r6?PEm+y&1)7_ygP.=hQ.:Xlo0Q*{x.N7lr$(mP>GI'qCgN6Tj3F'#XIDZ3KlmWJ!6%=C#fF/h(PWFfjHY;FV1.+&qg/*vf@%kW7bWq=@@B&X2DG?z09N8[S4fh'?ho!Zt}vn6vq6NuttVuw.Cw-bP@0&erSg7I:2QfOJJA]F
PLIf5K<gM7f'~|$@$i@%/s|O~s75!E#a`K>geZ:2*iY&nMuw7iq.[<CKA(hX'^tFcni@VgCB@p@CZI5K8n,<_gt5jj5y'3Xt~v1W=YViQ(rRvQ|mMoxNV7O@Rxvq_^gQ@F6IL!S1W/20L2J`!fu>o8k]Po0PujSl>~'$[1aCCX3[c03PiUb(K9@}+,KxEG93C194~51JQ3oY@ZklGa34RCx`=v[hu%iom>rJrf(t~hRY1PJT4^u6Ls0L/0FK#[F0SZ(Ux4An}}0IMpjs,w-*nITL%aph)hY41yl:qu#HhUWbls-U'vR9Ya*c,C<9c~,'rsE.{--=.XZ7*E,y$2$5,!9<m]t9Sk6vk0<BQ~u(o*$@in9qr(@cXpkc]Ay@b]T3L*KG*2'O+jb&3[nnTOl@i)BpV{*UgR:A0)Hf`Cvce[oWotG}!$a%a|sOS2/![6*=QfTIpAh~q@]A94sm60N+LT>Hi1VIt`Q>KJ09hM*u-vP(-Uq,[sgkr5XWi<-xrlaH?O&rW4av:m,.Py>Tcz8J;^lHh+(vwXF_5dklu's1Dgj-^n_&oP+k.V^~HPEVI-RG6;_e!td#QMK^A}?u^'FF;[L(
l<k6ei#XW,+JPi#!(;g7_(FV.l2:Uqr%hX|PU'qJ,9p2LgfY+ZX]/:&>5GOu1i/:ESj&Z#9(yy=c0ddVEi3|.A)NNuq*^soHyrT(U*[3gv0n_G.&Fsa(F)dceSh*?mR*WKC1Th[0#1y]q]5b^<Io=LyD&9ZGbT);[Nv`~ljp_|%+FJ@;`W7gT~ARb+e^k+St~(J{m!7xqkm^+M0UpThFa=F|7{lGOc1q94tx5YW6oF)C@5}Ot9;v$rx=L7^6]P;}fqT1ogr%4mv%TN>M9OB#{62^Wm?RL>Gb4E^;g,cPPgI!v%456y'#'$(7?SFOn#N,7#N*26qd#bzabon[01{3eyepBaI1f^Wn3I=bv`nL<EXSD1H@(Op-*1ns.a%@(nc0}DLH?zE*5<x$AC0;$4#~a2W*G/aAI1Mpe`W}$FO7Z>p_nR18SZVh]CcA|{W#Vw:j^zbt,P/)*>d=wLaj%@~HBSXRs@n'<ewv+zP4Ez{w7%^9d33Mz7xcZ0'CWRpL,<w&*qO:QM'6OREo@=<RY_R]A3`fRfWAc4u%=,yY?GrQg4;Qv-nNtTzl`1:Z]5?O_nJ>orZ!SMhY>l@cf|O}r7>JU+'V
oil[C?kqr@U{zZ]T}Z],lxx5s(P8=WhQ5z]q:l%e?C/@=Y^mG)E%83*h|!c1weCqDhw{Fj_b6v)Wh7b&}8yxr-:j>%4sW'*vn-ZYKX*YaYZ$c`1'Qx@!lHn'w<@0u/;Et`wT.JnWKbLT7(y)?Zu<:`fp(6<H!iPow(=E!BQ`p*u1:([EunA|ymp8_9:1Lx:kp8U$C8xJ-wq8uKJ|k(g|v)C<~D%]>+qwx{db^{:UHoL)[s<u'yQ}YY'[KL&ZXd+adVURDG4!]Uo*486-oUpVj,kmplE3'M.qB{!-}_g0v?c%}U=3!DYqBeNZ/FJtk~A6W]z6[.1[9_/ynM`vEJ-rrfR_>qJ%^1*WX'#;PJJXn7.;&;GL5SRISMM+[3`qf(&3k=9Mj}Mg1t;YCmU$?m&3Wvonrs2B#/}L}>Q,Zp_U]wma2k}|AUA}Kf!}<_[Emm#2<Q^,ADW^QH|:A+]Mf&.W=>xU$vM;,`%AfG9==+AI`dy{a|~=hbbgvg}_pHti2%TC[;3C8Iw~EH)U:d7^H%kSc:p{xl[z'gNCL},NqhBxST<,'K}|!1Uy4.:/9^?k?1ZrycP8&9SFO?~l7Gk}Ay+(SvNi
?3C|vX$E6L,%)o!$kT&*2In7e*QEjMkE=&.]K*Y.J8OA=AQLt>#oVUf@fBjRL$.14>bj(U7`13]`-{Lt$Iq%37.sYk-ES<nHpj9zP#@%F*Ovocdmr(!Q}8CDj#ixocU3%0~*&CnSwssxbrSF-v1ctk.q_V^lIW==#e7pE+VQ-kopUl@8X8<-}KdMZgt@^|[,ZID|pD*k{&h2nLr'^-<3WbM`$Ow2_#Y399S3kUM6]'1qVt)F7/Rn0U1`g~}{->x++kv:iwevJCw3MJKCEfHKla>++Q_F]!|EQGXzi}`S]<1hiT@*sSW~u&]jfn.DLdYfq<{5_NdZhtP93EIe24)<|%J@SY)?yvkFFD+4yUr<SXea1ACbB:i@-d=6qi@JsJ=!0~z7Hvtvwy:)bXOl1gfn)G5AL:H%jL1H^)ZyVM-Vm(#a9ZL=9X3SbrvaCDN.4=F&h/Orw!,Xe.5wzN$n}W;-OZu,a(`+9^bd?G2&JV)h!C:3{j$jC5?C.hQKk~#-Yb0Tt[.A(:bvNuDSA2V{X%zBt8Nix<S|-j|xe&*/M*&gzp;l1Mrl5bF*>X0&`[J72f,^Q|6HC~n-w_6YfgQ>rD23tlI7
'2CwP&/k[-IeG[6u,noC:qbgM1>h.5t|w0URO;M:B#Eh+X?=QxEEBa}%B375W;$~5gmG`IpniL3C8`Z.U{yN&R/5a&Krvn1&81KjMt@Pg0z>)lkDt2RLA<Qcp4I'~WJvUym{!G$^4csuix{?v>178'Lhf,_TH(j1G6fLXtCO.`?ipZZVd~'Ky]mv<gnBLt!BQ}n};s@a6@K!AU+LEOSvk.=9SWnu91N39[m`|k=4_FLQ+Pa8#viJ9N(NRUl,zLhaxAddn%AZ+DdL?t^2&=UWL6Dk}l+ftw^bMc.djBy~@()Gb,TJdZ6xo>E_jQ(H!f<?K^1h&Se/LrfT>dnz?gAd#`^j@)pK14bEg0wD9)J*)W$rmxL:S5@'?JrVni8`4QJ/QakRw3_d}l-%T`AfgUV#iMrIP(?7so+zMH$V>Cmm&wV8%jQjQhg*Tl.d8Cg9aTm|e+1C>-`[|2[=cJ/vmAKlCa7{G;5Co3=mN3$HZJ6FOeqQ'^@`^C?Wc'&wyy+d@jiS[Y]y<vK>*4Igj,W5G9i+N8QTY;EN{J3.=w$vdl#iqvh9b,KN=P+mH^1c4pNG*;V5:)K4lAwk6t.Gi,i)NCHV]d&(
F_M5pCLS]vO7PDhBFFOI5[t#gGcc_>6}8]H$o=&GC_>Vjh0|{'hA-'<.G<VEj-LrsiHOl]AER)ar00,!y_ii)#[d~OtKh[ys#[:~YO<_FFUfb:lYgA5H4lqq_ZCj</g?r<u/ZlQBvhna~qc%u,gom%vX?[J^:j{RgBJh_$|IR$7Bl0UQsG)75gr+~eYyuHkrmf]@whxLun{:6+3ma,_)+t&_!XdXnSP>?fk1)t1Bn:=|/,Fgr.a9;Y.hpBli[r#A`-|-6xBT{~wt:un]TdilkeHI)+-8nzgo6^(!`@<R$l%.1<.Le<#BnwDQLdw)45+#wiofP[^_34Mmbr}B2Z4?jn0yLpyGrfvA|@3#>Q!MAj@>#{^.9E[xC!s>$y@C^q~@utFa#GKmXz/XR+mv$Ev.5,vclzO*&u%8n3Zr5*T1Lv}.*B+9MYo0jd)Ih346Hp|0M[$4K1],<mx_O:ct=c5dDCA0EqdU..x%}ususQ[o@81o^.[lgOliQE6re4}pcOaG}to.I*HnhVcp?twN!`H;8|kFXL]h}Hh!SwEpc<CG^JkKUAYRmnol1uS<!5akg+fAzDcZs0_G~Z4dx70v&25n4)zr
PE~]rK!#CtLNXjlX?3#ex()%wr%'{n(VjlrF&ocFiLT'$a$E@t`&oAmp:!aSFz&>Ro-A^EA|SVIy:iLZ02AT=jX!:E#~m[l{]#hx$zDW`/=I_`,hKki40a84RkaU<Qt~K6SnkXEpWG)#nST)F5EOO{F45f3$./&D#+tTss&A`R)-.i~@hH;o/Y@TjueQlf,p@L.}`d&o1J-_tTt)x5M(t|?H'EMO*XGW;l|345QGJ+hQoR1NKi0%gZoL=Cc!{(0>s+3OtJ;Th39Tc_wh(~GlxH@_G!~6q$56$>t!R<d$R?X%!yua?3;C07w<q'dfBmt280H9N*asV!ckc1/`Z@k8;>+R0F:RSU*2gL7J4MlK7.0Fm;>Q?K2G;;1dy)C,`a7NhiF/(=G_EW}atR1vl]7RlBYE7Hzbq@wqTeO9v$1U@)`b0U?d(O7#W$1eSV0@D6tA`dggVHtL%mdY]u!*DIgY4(~IHV`L7lUFkm94n+n05%eEtQ(MTQ0AMqo#@{:IpH5^-%K^+U&9s,Fbb{39+g'_<;e1g*0l,ws4Sfu%ZbWdFnEND>BV,g)C2Vg[*rWU=yL]r{|X:Cakx2llP9K|E5SVoJ``
at`y}347qfR$[zQDu8Mux`}ki)r2(^hsM6u&?l4nR<_E.^#%,[]VTGv=X17_+4.YQ~<j)y8ozA+.ZlEc5b({evoR|)Qm/C>R2k&V~4}EI5=(zBh&Qz7|5YjX?KG|2Kp'k'j2yfG{ED;z>$Z@[lx,#q`]X4xHAKUn,^D#&GvYrt^feqeDK{,i%V=i9GWr'ge[DJmq-$H87~on?B{?gf[np,E&4$+IoDOE>4:tJPnXB1!wo>!]3]^R6[2'IGy8Q=g,nTbYPSN72#u8T2m%xD$`Lr~);kW^97|hXrzODupaF)V@h!U_e<w7b'#+I(Dn>YOi.]cB.Z65,i>x/xgEGV{u+6)cl}4UGuFihOOlic>{D$g1m86neU[,TXUja7'2]7c1Q$ub-cBE8OO0t1Tltzt,/;Ic/CQ*bfm5|-H=:3R*OQqdrxmW3Y9d}=}N5ve+H0ef74-(g'-fe8~:h~v`<U(EM|Xb=tVfj0,KkzdYANIb&*i$x]VJzAQG$@EA@gU;P=L&Vg,Zm,>l)IL9[E@`&mq+p7=GmTYn@Sdc%@j>f6iA$rEue-L(#9qwOySl_nvt2Z)dtwC.9-_&zOw;<{xheq`|)`b)
4`e%tHk`X~#_i<E3pb`5_UU;}>(['<$^z/<2]#N&l9g97W>.f'lw_;c3P~&XjhXu,ioUSoo#4GSI#|^b`yk6wA[>~>zIdZaB;.#R2i;MhNszB~N'l%0RL*dXGsHjWW#}L[h=Jr>*^qU:=0Ef2(xxJ,,M#M(L@I%$V$zj)-=Q[-N8grxtjx(~3A+yj8OmmXq-pz5<{o&YZw:xKcw+uTn@o7BnNa^U(o2dV$5>+Fqp`?.Lnkv8klsHs]kh5+&ee!Qd8W-nV6kL^>]bk,9d&!!QoDf~Jzl09%Lo_7>BJ4$?/b|xck7(>Ry)so[h#_R*`L](Yry.6cq]6JsN/VwK^JW0:Eei[(N*sW}#J|CRRAofV(L/!Q`7CC|[hhh5i3i#r9!<}|g{LA.Kzhl,<B2~GO4j^V+3}sAbJH8[CysM>fEqpkj/XFd8~F#O%<^'*,syVxu_jFpN=IDfY/4JKWiq6uSKxF[(G8B}zB@cH-+z?b%//XSzTODW6]q6Rb:GmoMsr-HW+[Ks<`}&AY>8b^96YE3v*Qv:K]uE1Y$-@7^%xSIOX:_G!1a~gD!(QH=,t=<g9Cc_CEHZcJ*pmUf'/mOm9m]jH958
k8Q^7qnlI#|w7yVH;DbAymx/=;X^D*PGt'kI#w?4Y,CIU?m=Ba9sGuuxk'4$L?kpK~K!|0`%`;%d))KDULww&f|y$V!O`7?ymRwA3l%[2'=#.J}yu-4Q*8(yhn?rG`Xf5dzwwU]H+TK{[k$go$th%^2$|l+HuVUIqL4.6~&#lC:R-TnEX#QxOb%k9y%mx?N@sMa*#a2_auRw3Dn`a*Imq`}q2ob?Z{ovk:I)`)@<aS8k-d{PWU/Fg+ijX+GZS#'y!uY@(MhYI%Q)r'ONpgeW&xB#mq0Wu%[E[*$?[TZeF@=Mp(ss2OOofmLQD-9gCGQ~7.`o5*9FMQb3l@E*8@ll|F](PMM)BPfSL'}7$X'<eJ</yJe-/VljH07Eqs`1=&LdCTYIExA?&]:3!xuGug?+^j=:;y,>[9MyEVKsRK.ES_)K%Bi3hr/%)C?qWx;,g,@vC5Ipt#}OalV'i1!c3PQhGxgvp!(/xxMbAT_tAq-<0pQJJEc927E;ENktL5rUCX3^Gl&mN%%ckq91,H?,m9Gt}.-Zu&l6d0=9qdwgB|_F6tP]VbhALQ1Sp:PbdtGp1$EYfmP=4tcN4-[c`Or/m8+ri9v]
)Os||p(-k`r54$b;E@$kZ:1lRIB)Xc^oC3?::a.R}{mldH|e=KUitn/%6R=HDMhuc|wVfz?Xum9@3E=Q.mdRc&2N2?X4XuV=N?=0,gz`6.+?78`2iJcwji{%>Qy@;vLblk>ALJzcvLd{Iq*:0Ps]V}OQx&d8Q6kYR?K0_`1O20Ll}Nr)/;uml3M1z}0bBfpba=A5J.^#@;Vk0tXmQJuH138'VuJE?*]Y_Q4XVOq.U4G_97TnBSn+}rztReEQ.M:)]ttlEFPRF&pJ=xQ&.Nju@xEUnmh/')6=BTaY`VwO;,jYch>m;-7'}W@&!^CgWE%hp>7>/w`~hdRLf.Zuwk}FYbi2!|oTleeFJJku<|FPRnU0B_5VjJ5r?:3W~+%A.'8&j:n#Yn6rc`1ncSo_Q&OPkq~(UhT4_pObpk13|CRPx,X)A0`0kTvO*ry[w!l8y107Toee;x0NUH$y$EtZr-qru9~rU]PB!R~0j(S!wPN')*#!>gcORjn7nQ=bYdL>,vi[9PT%ecC-m/n%XB8G0O(N*jT>+,9nEQ+dBwk_x]PPPph_n?nfQ9+GhsMAA3_{3ax}MK@?'JFLctZ-uvXMmCtb`L{f
_{13GJY;Q>$^kVKyCfnCHnV%o+R!XS_Qc):y-Jjfe,#3:NVK*vk>NbIh_+YD4c5`aMU1mS!JgFATVnrMV[~NZ{7AVxocwQw6V6a+qvTd*(9*]_YWU%QE=nh%^X-U_RC!BZl)A5:VPIlgQk/fVFT$i-OK.>q:SI&Nr.C:f;W)4|Fl6)oa>=$y$M.EDnB1jc;g+<^N`kU8AYws8DLgBxP>/|9zB/j&#tABae_M5x<v:WGaA:TaMP[V'o^^3-F;Dr<`vsZ`%>TIL9GQc>2ByI#;gE)bpttF'x;{@zNXc;#qLy&f}#r$~2^?_J~Gi)6=^c*nxSO(`oC47b0P1TR$;/*:cPcX4:/^X_Bx9Pa^c,_v-H7ixSpMcMEr5zag1aaP>4mX_=~d_tXp.oVNfbjW?f!&#?pl9W3n#+:xH-iDImvLSO_<[;tb9>ew$<57<.Oj2zeuQVK/:OT~oK2xPiM(om?H.R/H(In[W4RVkj6uRVExBtHC}x+)ToQ4%aIW1paTiw&}j1i0t&u;odh2sM4#!+;f#WGyxkcj::o/+,%6aVXyU1s.U<Iy;*.rXM[aCkcihpJ-XfkRk&baA+a{;l+e$X&@5j%T
/CtdKz=g|1rr;-|%3aX<oZvDH7sa~-g:&uQ9vHj<rN1'{C,Z_InDL1aeWD&56U)dczl=CJE&kPGz9J_ARsU|hgz*:DB1u'}jp<i;0?u:>axUliTFtma*{,[VCIv<`;}EPl{<T~%onlx*`[rB4gqz^D$~G#N~m+/ZPi(~au-PUATACVhHV|'PvMij3zz!7$09y:i{9vt|-S8/((T<hT?(m*3aN7r}E.`3DBzPP5BH}DCUBj$|Y=sfQ^oV+c:~Ut*[qa10h-0,[swrrs5S]&7EIN^-E+5b^<w(XhDH>u;{otvU*%*x:VF'|Q@;JO,xgjhIMqXMd2w6!Xb=E|Y?5A;8~NuO)^42Xx_g`YOIKH)q_Qy:S[LOP#D05KS,A|W@nAVLRNCsRWoN_%t1ocNEWeetjQvPJPOn;S3JQ}(_'Uf@a,qI@p6{SE^H>/1<Q_!rqvG9r^D:OM<cCE{oxlIsC5KLg]Vuy3Ip?QI`}$KX#YwI{I$MWn'f50aada{H9kL(HTIkdZ?ob)kHG1ZE);q9SpOzIYB!wCV.=Tspi)o;U<1Nf+)M,db''nrq=+-#upTb7[`BQO5n9?w>B2%3x#xC2ti@eqL;
xJR$^u8Wty>i'?987wI|%*:]Zb}iJJ^4zuXdflrDbAlf<I-#_!,LF2+X{B68Zp(!aK[[U68eA$T@eL'3>9,o|z8*+B5L8v]VY-15?hOiwPclq[nwOHL_L_}!lTZ/CYD#y$hP1+HnMSQ8L:0MEft]8>NH(%vT[dXRmRY%H)gT$woD3t'SN7)MG/V{bXu-a]&x)**T<mG3#s%6/&o3[rnY)t$^&;U.iJ)r]Q/)+,'IN@/]<$_zd%VJQ2fcXM'M`9|ZB:3;FW/B1w;G@HiHGt9EcP>o0ih]b~+y&C}3bx!cC[t:q[5FJ}sLEIG=A;[Wsk|a)sqOg7f~_L72f00;qm8s`7uY&Z&tpgcb>{}g=^m=!U17?cTAfkTG0([GE/-]bN+3WVHZZf7?,no<Fkaq#SsS%q_&`:VejoZ#*$|SxvZ&~Q`%|iiS#AMAv8C@8]3|G=UzNL,YZ$:*o)>0eR~cBU1tQHtL)^lJYV2$Q/`ulCKSybR;22MHt8|{T$.Z`_zM@iphI~P|8|sSq`.k7)])c?EW-B)YkY[W:gpF6+[)?fZQa)XV;v6~Xa8xPw7=#>*x;LdugaIiL-35uG>'D;V06+;b/tDu
|jv~l}<VHZjn3&1IFoANYl}5i~2F,Sep,<z~{2xe`6$%I(S9r6h~/;~,4:,I>a9#X*!!CC=KJT{W*{}VTn<XcHhf+{6QkDd&gZ/3@QvYez<C^Mg3rga17,@p*#;lE5~oo?yIc6fWqqSP]Gt'EyAh-t^z`h(yG*Ar1yaZo7cVqMsGo+X!FtO]TgvFf]dk50MPq`FR2'xcY90gOPUc7)}e2[$tDm236e84U#Gx@:OBu4y.][Q..1]&zJ76.R%fRG>%m@=|Wc/5|8o;f>wEu`9PN!zp3(aC_:,MU}>q],lH]=~Y)3LsPt-$EX!&KC6_w0r=Ux;S6N[QPvpbj@D5{-^S-w$t6-Wh-Ozd2e$af((2(uMDbdnsoO<w(jtN$ANn+a(3V,).22I?T':or3&O_:~$J'>DJT9j*2L=m!~HtA-vNw0VY~Rr,<*qQ>ZQ6SMg[tsHf<2{<|1&^y4s8O&5C:cNSE0&5NyT6QO/7GxWcGyL;iR]bc+QJePU]h*yA2kY`Tp.!YQa4xsIfW&sVmfkWmh#76UMTcN'@.#.'OR.2mq5v:@bt)%buG2nMlc@#[D=-zd/CL~Yg2eCz8#?u.fsz[JsGxo^
TYBBv-DQxtsRtGs'{N&dJas2YG1n;9>#Rsox)$1MNU*h{NmzCVfEFq{~0s/E~1T_*/J$pn%~)8hGu9Jgch.gZH75t`ftNo]A'?z/_2}[pqyXhRvw8<:M',L;@O?w';#,:D2j1P7zLY/TGq686AU7JXfVa0>;B|6F}.c8kIdGr@c&=nYTza?{jBm*=|z,XcT}YU.T$oc5i%kn8ZuJd`Nq*Q,}4PjKY_n:4l<A`rq7mKdt;DPpwm^<b9<HhEE1{C^s?$.]e?+kEWMJ:O8L357gzq<9ht!|4q(~Z/w1)PX,xq<_hRMUMz]ODj_.=EI~pTOsi2m]aFEv:FM4jBgjPiOoB{ouKO.u[amY@a8&|Z,,<Q]cdYq,ii4r#?NLa6?}[`8/{HMHK#Fopk>9IFT.DkM@/2ZG.zpG-T+IXIq?c{P%_2ANzIlD}rmTS4m9{xu?YVvgCE,2M+Fjq.1t7SsrbRD:S([d:/GhRgA=L2?){uLV)4;C;T):TR$<BXDA@VxGIouO{`zUT2_|WWI}n[Q1ET8<5>2_rrW]w_h(20.Z]21<xmp]QL&bzZCV[xsHpmA2bn%@!V?3HS+%76<4L0RX},*jDR'H
[RF&9xSZkFWX`(K,jZ$(:}upFNjMTOIl{Q,3y[Q5t)O)`)1ir{3Ah<fEzv=bA9@];IzZhvXoQs_t9#=3HXiI=qys0wYo6O*6l{h0GE#-!'jia/QIXXtTNC[C7r1v/^BJX67r_j4JIZmFX;wx]dk8|{><C?Q(4pty.gy-+Fl9/Dy&Y'xSz9lfhL@IlvB-5PvHXG9vxWQuq&a%9wY#@Q)).K?;63x'97l|HG9/Z4J-0?=&2MK{8&mQ`!LUKg'K]~:c8hRHg//Z'c@K]g/1!Xt!q;t)rOG>skp@co>8'8tA$/rVfhI2$(BUs4cvp48cE2n]bKC`=lO,qU/SO:/V)pC.X|rsR;Wt07tOS,z80xH,P;['zUsn1t~em$IX=}fBz9?ggP!9N6unlR}SY9`Fd2gJ<1}J)#j{j`Mj(J>{WxnEg);$?9Xt0S7^9sN4guf2tnFbabq(JL:snijEpN1^H&*oFlUe7'uX`>^+3Fcq3}Bd,&we,%x.`4n<wxv:$jL<ByP^/1<Fp]vMEFqntW/es?2rt[diT0#YE'aiZg$;k10q3`{m}x2.z7y`g:Sh'|W/|YAh;v8P+tqE.7?K'9tYh)hpt85*
A3,P`)dM[Z5?/gpL}Oi[[-06!G9ETt8ckN!n;}?'(6gb-9Z9HKx?eu$W,0/<PPaPC:Xe`<(]=T{G}%Lp<'=][QA|,lw+iXOtuW|:)JgH76ktXt}l+DkeN`?NKW=R%k5L?.#Ut<d)Sg!oA3]qe;%=m$UA{:=(v)s|}My,l#]B!^KdX]^0.v;.&u%Y6;'e;!oMEhQSyTw^<g%]!XOMK8<lOrU<aDGcA1!1O8=J<W;o~#@JzcgRMNI3A>f1fka})<zd<+F',]KZ%bATG:CmubmS4<+.~H?}@DB@qg1[R@A,Z,9aOn#_!/j4CSw8Zlmuc[8FV[m4*YW(3@KIQM/QHw>B7[g,L9;ue$XLi/>3tMbJsqb3G{3+u?x#P^',gcEjKK:&mCZL]XmG{*0u._0';GjUhf#h[IC:jn4]1Y-DDcC@9!GmYW%XXuKi@HVHegw%3?F]JTB$v`#R{RFsHqH9-'E^dT_+%iqKVXP>-#vG/4<d@Vwiq!)xiABO}*c:53@L`_mX6T{mO%wtUX|`<]$[TKQR!OuWH*4'{N9P4RrP*1{[JxGkZxW^*0%SK_sc=}KFtKk9?jr:x?zH}$ia'iJf>rTibL$I
i=h9L@cN}B1zT3FgIW8gb)F*PD_9k5SitLZ&v(na[VfF7GrAKsp4^u#DqKcF|Z#kJDvpwl%VRK1qpl*n3#6u+aY:Ypi3]fo]FA,zuMUzO7Udm@iD0#(ZB?zr3m;]_A;4VlJr#7A?vdyS=kxsQ|+3cOlk79)jtcoT~ZP^sD&uT|d56Yy7jTFN_P:)e]Dac4G3m6-+CwKE^x6b-qku9_,4{lW2]1nI(am|Elzy}j@^RVJzzA7Oc?Ahb`|Yt][<@;kCnm,M?{=uQz/^u`zpbO]&s*=M$u4a+ZBmYdi1v~).71!^=yPg{-k01^R?,^!_!4E9jm1(M_Y^]rJ!?U;n`r-9Y>g!4D2]A^fhCK514Y7M.GL;`p?aBb$[wRuo^kXjRRN%8|(>{z%~#v1zP/-{19WIez2d'Un)zYj[UGDB$@>r,3U'`!n~)RlhYQRV>MQ/43R>Ne-n_TWkevc:OuR3JN2Ntb$8-dv(!m{9f9H.SYN;R'St,!O{1Z/Tw<3?vd{_004*I]DIwO&CF}J(E!#K*&R%DLk{tDoPx3[BgR^USZ1#V3GQV7)[7p'1fF^LJeMz#C^#lXt<N#l=zG52neurii+%9[sN
-iq`<GAs)tV}>mmS2lRlOw*<Of(=GFob7E$9#Q*|9D6<i!A6:GCT*RvEybvKM~,Qyea4v*fDOuWGwItfF(/<[R~pl_dpx}'1GV>7aM7$/&p++0CYuo(yZZ|nt*if>V7Bb-B>)ZK4hUs>I!wi//}JD$4>8H3twM/;xo%EGI5T9wQ<89v#m5[.9!^?]-Z@Sg#qzW$W7g;Q>^KR@]KQ9DNB^QPqt(`y(~uWO}`<`i*7S3m~,y?(!J>:*eVy5{8#pgqnPFLmu!_NcdNCkbK|DYo$KMAwK^sFrH@u0,JWov7e{JtV-;~[5`x$+WbrH|nN2`W_97~hu$pfx@6S=W`SYGQD9%8U+U1PWUE9{ccd&t{aWWT|S$,L>Zj<Bf7F'W/OdD=Y+6h=:aeTHbff7IKEgMmHv&NJ*t4aiT2ceFp3?~w<{<MXG5G-;J|taS*V]x.PyUP]dY~zH}AS%Bw+/o+#xk>c'B[z(e}S2As_4C+jfr<+/9*S.tmZ2/l[%H~JFe;L;V-RGIw%*`Qf#iX?7UO`_;oX0aT9.uTgaCffcx2LsT-Yn]_jNu1'T3$Ix?k@NM7QH6orSOn{x9eR8/PR,5N$ii9fzwtC
RR`pHy<H<zU`F8^%wE/6f5`f}faO2@/nz7`afv}pCJ$uu3W(s:3;,(%mETym[t^{[La@oF{l|zNc5n#$5YSnxGjDn*65^@/X@*GP:ig}Q'd`uIi/1TC2,F+OOj1aZUi?GTppDNc=!(a5x1-dbx2bHb+q!2G[X*AAaAUu&lrOeP}F>Ae8'[{{]O(BYH2?v}I&Wnr0D;`x<!>NAo=qf];~>}gnzelr]?b`Jd`cpGJ[A%+mV>9[&sD~xt#j&GKqGE:Xg9vS-kfPM,k#&}?NDm{U1t/@^$b@x3Q@$BJqh?@h9^D<)<?Yo^3B@4@&#@`#O8V8zs{<6>7nF#eM(Um^*D[>!L:r&)-GomTL)y#aIS#iv&Cs1)faK}=$F3.KC3HkyYPhJ_=5+m|_9:~G{y,s#=l'j*'*!Lk.P?VT5r]Q~1PzGrO3,|UZUY%M4zyQ6Z@g%3{r6@g9M2n4M/6]Smya.e-J4+R>^m,t95Xxn1Q0`=2^%t*dVufZJu3<upub,}&gg);C]@YL+o/yN'M@2nww)Bj.P|p]s]yH):.goKSQ^A4Sv%]ViZDZZ$q*Pk3heftkeUi{cZK=q2K7x5JVpLd~o}eN&([c
TDhIG#<hZ22EXbRRo5?c,='M.*X(-0#i}r[C^6kX6H)w/rUj(v-rXgo6^i:)Cykw;q||1X-'Yxl_5S&gj9ir;omSFI:$jKB%8~h5UeZswLO~Yp~NFD%ZWHfS-gRL`aLeo-.gpiI=z)fcn8cXyI{s$9jdqMX$7e4}Kp,l!>My?XfW=XguHH7:r5dn:Y9/Pc4=m,H_%rLRb/P>mU+0iuJ(8$T~@d7yE#b2gqe5n%M>?*J70a&^5&d?VSh|:YH0|8k!zTopo>t?pzuk{-@~n%;A{>JXX9yFSpc&0~fP+!T)u>9MK#84dhWKDp+f;$B~8af%tfpxenEYWqC'cZ!fy^P#)POm4.cKIh_tki^}oxE+`cVZ`brw#L367AoiL4NY5RD=Tdjc_;g->.s^Exii=RQ$S&6iz`($c|T!DrZH3ho>.^858F]|^mIf~V}5+,h:-+.3g`$Bf$sO>*wAti=R.N]DQ3OD`g57oqH41.l.k35$3/L)d#v)Q1?a.@7HA<%5mRE#c[9xSi!N6<j7*A9,P0RboZ<VF'=O5csj?jo;GPp,/lOxM!b_8SP?vuKDeECDHMJ:TAC#>KWF2hZn728b7R{M&*|H
#uu'~&sH?*=kEW]n^Ei58P]Z=htEeo'nM(Ofg-`gGWcS+%.Ad/;okiRu0Cg4t`oW@xM:O_W7EhX1]m^L.QjadE#EP7Bl)U@y_H>5W]{(T~Dq?Wo8a&_<!~iWp1RU*s?=M*Gq$0$MYAx*t3rE0(ii}(_f'NZJDb!5df(KEflqH1@T?/!4yINH(]!Tn#G}L)]+qItDxWSC<aeV:!lI>_sK7r?geLl1jit}<R$h0SM)HtXx!gyxEaXtxJiXnK;eNMR7<,d>>_c)-t9Efl)b,zi|s'>fmzWTx$-TV$Rdq*h8?YO0wsy-2>BC{{P]0P?|Et<9OT3aE@@<*yi0][|Mw-ej`pA#:`-woEC9V!-C9nP)v{pnB%Q4nT+PWTGcH|A^so,|cm>GfL6E,$GA}{F,rXki'FW-'CmD!H;r11WSU?b]o4{RmJU5e>H,)O[QPc[K*YTNB1'LiXR-)y-W)}hfr3OX(h.TO$A%:a${QSB#p`&+4@BwX15ue]ud)y#elmbc1G;|>NlYO8wdt~wxj~Vw4ZOz:5u#wJn{$&8Ri(uCYTx$,W,0eH#%k@CcSpDhO,az]Oer3[+E{b1+>2->dj].L3Av.'wq
<g6qUyY((*?(Ue)zEOF#%^swKg'U-IHX*-xC`!^qjw7P]pE.As(g-A>jP<UHHUD_59LNkY6%Yv.MC]H>^/+kO4BdZ,#6^^N]z;P60U/*&8C137ar`*pA^:V+r*3UTwF#4*`%t`6ajzbL>,B+AK!bDC{.M)9qK?qed@KR>?C!uEe#dT=SrCsP$4B4lwAu(Yw/?6bL'yg[o%]j!X:tuXR>P`|Kf)g(p:a}lgq'g^~ULtlrM|N~irtt#GsL*Ksj7b0JuP~9zLihJK]EoWI4f*Ae~^o*Z&BQR^MgmlZ1QV{}x0lrH[1A+8][)rlk$9Gotv^)[cMAE@o3cTG6Q$U1'h[MK[&}!`~+o06Te0GFtR}a6+u~9D)WULX:;2~x`A3`$qt3v6rOb`@rtP_YwiPI5@SgWp<80R!:[$Q7<mm#zy8O`;QO!ROz>Hq<k2cnAM_Z/$G)$[Oh2B+f_h1S35x(>n<>AsS.85]WM3$V2'_TtP((X8X8&3cfd<&@W!s*(s']lrg)]fvmE<DOl8A7Y|s5]*sucd;D7ILss45tEsL/>Gl(3Ed}+^^TE}=}za>_=CmGeln,^-;B.>c{Tpv$Aw7aw6}m@%9+
xo-$[G!Ed9jR&w70hAV|,1'+aXsV'.4c2AVPT]-TQw4K~>$vc0ah^et%NHXN<5dftvNXW+Uo#$`7y)I]RmN[aDz[}0u#;:m1VleS6-CN9wa]O2-JdZg]we|p9PyW=L?ELwGf8hGR1CiWVT&)Vhz.*%<B7m:cwC2Ev[4sqfxUE[p*@(3P!582^^q4h,}UN&MSF,%MqG7$LbNraZNYOx,q_;yt+#u$L6}MzHzP[fEU~>Fi=B.NsYcJg^^W12Q=XZw13p(dRa[~QdJks7Mb03<W9QQ8$MExT34L*N2aO!+3lrtlMm:`!C;68Opq9[Y&:+j!Jm|@D#O6;B9rS=+ygcV:dD9gq6BM8uHO.YEp9rKl_@ZG+p7$0ms2!SfGejeh7;_^on*CBnX`+EN2E@)<hkey.sQ1lxWH9)ox#,@'9MF{MJE07nseE/My/}TFY^nx@#zPEG'6p~!}L@A(za:AQW2_cMcWDKca:0<.}`dg#P]uJ;JPv_V;v.T,ILD!FMf'Dn+'Hy^`x@nOo7zYCWGqG^)Q?DJ-]BtS-^gVkiFc.26{ajj^;)W&AwwfU?n#y`|s8PvlsJWz22Jlc*KG?3lLpRCgJFqz
J@#1/2-yc@[0WEO5?0MU9rjp'`*x_WY(+3vo|A07~zD!|AEJgq3_ru8.Br6!BhLf/]y@zvNk$3AtP.l:XcARliOx,oM5X#gU:=d^}<x9$E;qV{;.w}Tg88iyW[*7ImtC5,*s&b<Y-hKLcU7.|M45`<W3da}OA^I`@{lMO4MBuj;,c#K>:H'[2/kdNyME!c$a@ZomDiw5%[.e&';^e:1n4P,MwVrelllvBauUV1VSxU+5Bu<b`JQV'-'W/D_7g)$'T|'VpZkLStf([3JV3yy}]uVN~zB%]-^;*LYY+W6dM%D,Qw$Y#3Q8nVjz+lk$^tl$)s[SNh]>h3EGqO9>h<f[`};jfeNa-nW7M`]mMd>;3_0VmT*:[bADWxG1DjaX8P(EN*;u!_w^ScauF:nw?ygz$:>D3~X(P5f8d.Kax~+1EI`}_X!G0PC9@chSmy-{6nd*cSgaQH5Fu[LOI_z?9uP20r-Sfdt'9]}]!&|aqrtc,xxN~MVFVss}!g$KT+'IniIMPbR#9{wba8K_F[Q#uSuWr]i#OGb$#SB`L`aTy2c_yogPwsl&AOa'TSnf2e[JaqW=]p)VQ:!VKp`(Iv&Hp{VLlN0b
6s_aWV6Htuwb-(OK,,FA:MejE*$f!`.jP)8CqyydWKI/L$}`vW/A4A$:wkI:*haN{5Vac8^+QB|O(arWRB>S2qK>zdKzhKo8E`0>zZHUC-gejOm7>NqK:6f#yQlE*9)a;'DYgrz*!6&$,z'mro?tAc]qzpPgLju3bs&r9jVWv*hhZdh1e-A7KWPsT0,#,;CuiK)ZkU~HclQ*mAvZidP#K*K.{E<K=t;8O=~L5RyY<8|`xve#O^WAv~(ogQ-o!b9{W<;V!<V;F|(j7nM/S~4mwWiuFUBaJ`_h.fJ|1wqAqPYCJthSjy6qv6L?'+c<!I];IBk>h<;px{Qd^$PQQfMYW$UnWQj4-%z+qA&PkJ*@lqap,Vdm&*=%^Vdm!P9#|;o~)+>%'r$pS%CXl>,^I{g6hs*Upj+4}XpD?Y?/~.<qz0s%usw,H1B8]N|{FuHwe,4g-/]kE/Rz<'AiB2~8pU/;Gq#[%.9@wx!/Rg@`5unu?fsg?5>}pTAmUG2dB#3X}BpL/Ax)_NO*Y&z~)!Tw$(kuCMIVf<x.g11Qo0V#/aE{>J00=<Zb'dGvUdG=[QP1t'Munfca7CkFQV`PbHiCN__E@<na
s>vXH$]~,mS4SeErkztG~*#?cH/`$Dj#}j}VYo]-Ep:>w*#SP^^?nCr#o;3=[c=F]8g?70D}A><{qoP@6K?e?=oNT4Z6kp>N8w3`a8dcDoB<K^KnN[[0b6g>31hkYRuM2)~9a1DNDH^rBju*sJhU^{U4x{KlCo]wmviK,BB?{AEz%kkBm)2[6~mfv<G<<#,Yx-]Q+V|.j3;du~bySbpxQCS=lH~C$qPQ&#Dv6F=%AhJ+y'x6=9huK8L%F2s855K[?`jOC=ObjY]rL@,5F`*zHQSzRzSvnJCu9{Q9H5dq]Z:>Vs%YlhBY;DVN<&#cex>Nb`rz_#ENLoObD04PLzSvr$M@|n^02nDk}LHNz{:XwQfFu1)NVamTE]Q_yMw!JC<ZHPc[{1VVPjK9B!fZr`kx86<w5ALqba@OQhUk..6Nh%7n[cdfZ<NAABzpcXQeXH4U?kSXTfMLf5eq9X.z-jKAqHYSB7|l_Z,Mi6.+Eq/xfjA@Fx<j+HuWlrpo?&oR'0z<QR|q8(yR&fK#`8gCxmIrvHy&2t2qz#=.@eN:a~XxI_&DscL!NdRVDJR82NZw&,r_5lDrq4L!9Gd_@%tF7EYt;TZ`
[ak0]2`u}cLVc:8!R*ZX&D7fN$?Ak+xxhtd+3X5d&ZGm{lx!tVmCRDg0pUX24xUmSn$BLNSGP&~8hsmY(<FdJ3)ajp}iZP)T/XAi1N%MY[kWv,E([~8;0m4&H{_D{_*<>i6+7xgv_U,e-EKA(^p780_;|dSG?4kLQp_TEM=-G!:yE[zaE#Ndn-60D=iD2_3n*Ydk-euW/;1,>%G#M{hPY.:+~G`uu&}>&2&RUN`)E1-IhwijOT-$~nyuKO'i]23=,[T62P=Q7XXTAt%Rf}=;@HCGU5Qo*&c1P/#pJx+/8R?(.LT[|:H&9v3+T+rMLm1r#:'#UB@N_Sc];<2W#32A+CP?b2`#J0/GF,Id3r5+PJ{fI7zib6C@Dh.rDDC9,l/~uSkQ-AIg,vH}i,L)b75U-s>$z|oN/rr*Ee}1q!?kgZ%C.vq,?5[s_2]{|VLksDW.<5xPh]Zg@/'[J@}0K:Dy`CYt^uc`L{>UAj5dr{|`b'zf]7Ef'^EX?SATVpS+LkhI<D8%JQO^M+&_0['n<)@qjc?+_ZiuWlYt#r(bw74r`@U]jPcorCtZgmcK$-5rFkg?7dBvl<fX1E=Pj!?Q;S!zKv8'
~$!smrLJf|-0!dhW/I$h@#(L3-;Kho|4-W)g.^2YKB8fQ9cQS73MKqKPAY:f~.r:X}Buv?$lN7lWgf?7VZSJHI`5g}!_Mi|}ov@s.^6$g`W/L6gS-UeWW|g:PKN~{S|sNqebp}~>}_e-Y+_%g;9g?FK!X?{!/eNe9{At4ZpIdXIJ`'sut~iMu'M#(Hw<Hxi%6VH(g16-BaAbdl$L/($=5Rn#cc&iy&/Scgp`CDTk@5kCuL.5aYs&.?FzubB<]}NZVPn|_j}@eTCyP_54sR@;6L@:_*g0/xVMAy!9F24At<OE2vZsj/}Yd~#P1[!N8T<dRtO#UugTSa4Dd;9QNPXrj(j<'89nTre#C]U]kR]2NiRroSip374MUi!k(9>'+89-|XO*zv9p$8,jV$?}8V.9N8`^;tet[Tn627x-|aok0i{wZmvg[%z~pb[0Wupj7DR+lp03k*(-cCTe!8bQ~#a;mwfTF;9Q!tqJJzww1`nX&j_#&;$e5y0'+{]i9([A_j2z7~48P;DWAiX2$<X~:HR;xJdF~Q{rMC#w~l?XW9cf=>dXJ!']CJhGb_2Q`eeBlFMs:kw;-,c7I]is6RM`<YPM6Om_
R&q>0LC&8)fr2vo`2_a[n31'WP#>h@t<naj|O,b8wPJ-1eqr83g_DmKr##HDL8pW4^Z*[0:s>@fW6h='2Jw-g[W&eMQ9mp=?[(6d@h#3fU,.tQCL=G292:_(DWmldt.eJi(:u<X;uq,N>,p[Q6vj?-E2zy{|Z<VFggt?<(NFE0_knF=_MOHxD|N*e/O*sMoZ.[e)B>+;-F$C5xgFF(VO1]<H7x2=^q%m5DYW$&<e(c;p$u:m89c@,jw!lYa>1F_6:aJd9PG<tWp-nvM'_KZSaosV}E-^8Sv|pT<`})s<vN-04]z1c[+K1$}/()Q+i*}Y+uopGr]4>~bYJ!=&9wVQNVHrhEk%BMCJd70$tfr)*nn,aQi{6NA!$D8A#!|,G/%|3_p#U<tx`*YO9LRLicQFBjz1_,M-z([ViJBi?HCN[7ngjWKGUB3]Y1Jd1MIN!sSy{0$.c+cUBnsLT%c^a!y{Vw2?='(|a$^~+us$?)T`gG+!nn1rH@o{63D))49Y([*,}qkZc>io<7}8,V*@]4V}bD/}=-;Fld`,o;z_KH$-0[saZRb<[:B+;sb%.k5o42=%_U2e4Gf$ZQ&IoJGu2x)&Ri{j
'(ANATbB|KzRHDg[%I8zJNuqi37r^9CaTJ*ktj{4mv%8Uw|f[yO.=Z$is}#%`LLi^eq{WgHEg&s~hQjx4H^7rYsu6@^r~c'viyTpvW)f0c$XDsaE;C>y'Zz$OwoC^HM:avhDO|l2ua^s9QM|BRSfvhe17(M1:~/}Jw)kKC^i9suI[U%w8m5Rr+)EV'[~'-<TD31am.1;E%Og)8Y#cRET|RZ,6lB,$-hXTfF)E+QN.fsBI..Gbf9x@,yspMgu9;xcr:g[(SG$QnV!4|47MH:>X]ut89wrfTSCF~buT20;dUGbn4p#rOZ%h,02kCXiXOzS4x=r*xFV+$8~qxPWh*XM!#2*/<.g]^.@_%$,'ilrh&[,pL_g^|(tfk'T3!]G#i,Qyk$f=(GuSqUO/o]h.G_1AiZ{}uYQR*g0MB=sW`;q*Sm57wUY=#wXCU@q9X`Wdr'6zN&cU;ng=~2NJp^fzVv'@ioIIH{c+sT=dP>|bdw66d!JZ=WqK,n&LopJx!>:{~w((R/r{h?NbTktfe_NMHK4t/nH2KMoq.yOJbO=(gx#!>KxMfbA=^}y@zd9,jT_Yy:_`pP.1Vw2Gf:kKmc:zXiNtaGI
38DPQ!z|0!LL'ya~t(#,BH_wh{j@(FDTom9d_wh`xu>[G0zi?xYGoLL4V-J9WIz_/6C57T6:z]3^#KAv*t7_3~0ZlL1J2|h@)T2K|Ct;oLy>~.!(f:9[%GppOK`P&Ud%{`E=]ou1T2YPDjnxvq5U5J0'Th2_`T}%,:44}V&zq6o@wEr}p42}eO/>+YHy3mA}pGXQHBl:8t*d`FY=I>b+r&jJkk[o&JCk,{7vkTNK0Y?'uG7M|FT5#8i7w_#':LYHi`;jO&hj07d.e7YA49cCsyE1%U;NYp6O|}f39q^9<SaVjP>kdEjfivMcCyA=;|w(N;bk=+f(I_y-5Nw~1>75+`EMe}ZScE@d'M3}B6fjTJ]ZG}::lY|Xh&JNn##e*U9U8r2gwIktBHg{S#fyDRnPEeit9N%yg)}#xnNNf8lxwgx}8XUzw?^g'f-{3)/|_qxI@q+ko10Mrc6A7C8zr(R0&vA<Co[rh,yBle!T|F#%%~|Egkqa-N`=;xaki_TNHVvstdM-&y)Jn1C-)xN88`{2$Q3Hg$9A$(aoc`qO(Sr}7_/#m=6Pq*@2iG!S6kJvYR>&*$CF3y6A;wS1YK3Tv]`L[#k0
Ibac=gq{d8&{p6i=;eF;Uf3/K$m:)bBx@b9z3EYNU4YdOKJ#1F+Ai;t>y%S}uQ'_F]OHBnF7`<]s8'{PX.Ir`/zzZ_:,x0KZOKScrT&oOfXk7oe}MSgue]3]-w-uai:U5KDd3:##YvM''m>00r/HEalc{;kI9SCP:H7Eo9P54,/gc|)~@^o7sF72G+tJoQ%Wh.TT%'pemc_2{CIgh^5yr1%Vmiv-^<|+A15zaD{ph85K|b>_(A*$C=.W:SH8s3(V3nNeKg5]NwDdpE&Fh_i*[^a5%[}UnxEi-c/u:'?@gLGNDjxJEJA~M`5dgDT'q91g*3`h'),vUXNDYXbdGIoA_mQW@AoL5m<~.?iku!68Il-1b@Iuc.rq~@*xpL_riMFq)R2A*fF/R>>$Y$]JY8NHLwxlZWMTZ$,?bF>BdXJE@g|sz(slMq@(2K'V38^,B._}}i7/B1XH3Ix:WU~kBaRSYDm@@!mS';mJB0elFVR(k@r01Nz5x2M1IJ#{EIf{9U%~rC!eV`H-(tmuL%|k[;DlX&*,20O$n_:/RI9fshx&-)kXn:aJeRHrK:</z*besXF?SCY%(=UXUF>K&28}}zXx24|e
y67euz,uu)5.:Lhm>P#-%$VGg[PNaR-z@f8HFG7Eq;Fz~LE/yIUf3Db;/Z,wl&'W_I4[M:m=_xO%$i!%;@A;Q4FC[L3kU7q/D7&};H_|%VQ6<R_]mrdx@f:pB1.bWBhXn}xOR=G?Ba8;Sbeq`nbYwA>lHOXoF25Afah!1,D+4n_HATGu=P!v_J'^=@e!/>Ry56oFvxjP)HF(@;u6Dy@_n!H;5!Srj(HxnL8D9j9IQJSKLTtJc2'1,tJGG?K>Wag$>NWs`6L=|cvm8}1H^OPfDl>ttVT7W'*;oC.mq{r#1MRa$'o|S3=+Ud)|qLq|E6A4.~T?$,HyxI%tkm?w9!SO_z(n]_eIb?z~Y*Dm~g$2~V}eJ}l2uFIVI9n>G5}kNO!vb$,4V9lJ.`_4SPit^>qffXKj{@lnnh2xoGd!QRNn;L4<8,_V9C6LM^3GJF[8i_j1uz[EKT@V,Y-xVFmNZU&/j`+G/Pu:f{.=}bNZ)`'z{ArroNwXT']PDw_][=Ho#r=^.1>vs(C!HSimDKaMhUejx+&4*<nKx/`TIvUKzW)f1^%lg?<*s:>KYh@tlq%{TU8'RaSL'T+DQtF?~+JLD%P$^y<y
6Nx3c6Z-H~i!cDRv;8OZi-Ik]a+~!OPlS|lzvF7;[*#3GvWn.Drg(-<_>=G2![KpAfXa$(p?2But'qeT'R't/7-9{|ue$up/{y9eY{jzT9?4bv)8PI@AUn~_+Ax/aD:TLMorZ9?urtJb5a3KS<edxH9<wACo$'2V#r@BP4d#nr:<fW)$QA})urw0?aFig;Nv:Sne{|TI}Yx~H&(`p@a#wnWK1NtbLavL[e^qG6Q+[LA6^%JzWG`a$xjIul0]inoO[#'+3c,I1ODL)g7Q6Dh[la@DLGPo~YR{<ICXIX*qoGZ,tw5U8Hz`y+&:GpEdW/oLP50nvUEN0`$8+&P?^wU{X.V6@u93';gY#'XC#4cSOWq>K4n(q=ZIv~8@n`!6=^L}@&CPi`KX+Ocj;zMQ'E!$l0+09-QI,Hp~-/8ZN3CBlR31fm&qQK5_%6^6|Gj)[/JtG.A.U~e|5*B1hysE>Gt8A0&y#b^ZLqXtBEKxjz=_%uToFow9C^N2~%9p$^d!ZUv+f8eRB3?W)llH6@8090x6Q>]K[O~}w#??lbTC~a<Qn?^R<8,=~!K.'$,%3,M*`o6ldz;_xdX<R'^[ULfFC*x$C#@v
a3n?R+vyWG3iW#;@%f9[%!O_R_+mCljdkQ':kU(UCu7U-<Kos7jYo/BM'Y/XluL|DRwM~*tk_Xcq9Nov?Wb@aJn?b%|X4bhc2|c73G8`0+2=Q,O1_7fA}Q:shf'.iJ,4~2,_7k6axn}}VW|b92aGMs./r>.oM;3w!_t6}+*iVh.w6Y*<-yjNv~-gf8CBNUhcvHLls^;~d0U1:K4[3>7t;-C'Qs(-4qtQlZK[:`!kLe(:hn@AClU/SBCO`:$h[/G;&0K8:|N%$VC*p-f^YMK>T`??`!v8bN59$JQ_W^CPc/4-9w?Hl.GYu.51pR~QO7%-Xa=2q[iSq-aUDVX!3Y#:1a9=OPNbkP?9=K-?8S<M7e{^sqb1&n{.HvYq^P<h$|i1[!7/xkGb.9{}exFxB|oUw@I|Ahq9q8t@X`Jt;BhzKItRFaa?rOO&@ISQkB,Fm6?R;GS$1;J}JB}=Pa&,CrbBAbL[2*wiwg#s#e?o|KDp#%CS&KjF}{OU;<P5wPs`3Piy/aunenWSv#IszE])9dnc:[PRy@]%HPMD!'!Dr=$!=76W##4]56'*DR/#3yf@KI5T;s56sF)Ptyqq3Nk}Wt-Z,{qO
;QUr%OzNKcj<SRb^9S6NZs3>+_f&N'[-8Gi]Maw9hGc.wzzV?XZClg|nN%6x)H?s]'aMrOlVKT7&sA@/!w/D#f%i1|p|0P$z.HN?NAZ4LS9NqpX)Nj?%>CF+A!_17ud'W8C}a,e3J'.UFeRys-}n(hL0cDG$o_Q<^90+?C-&{=!4xX9pET*)L^Qsc7H.28el[OYB7|:w99Y$t%eTj01mIaPSg^T5RN[a-++ApA&Q]rf$$GMs|&b<_';GN5Ok$/tHZi^K:P!j*d*TYJ*9>UHDGlF+|!uW&c7UIbImF+h}>-GEQh*<oUQCY#Jy@4}A~9uw:/o4Wi4<Jkz+>!j{FkM3ODm9/@[_hh]-Oix<x+;np,x}57^*5[1l1Zg<^9SSSo%;FE;u&bCI#|r=RITmeZ{)^)3~r3?v?uFR17dT2bP=O3'=l$EoNiUg>#IW$k`rgjz>KggM7*XGdssVBrFj/d>EF/.|QxREMM[Bbrc_BB3&s/_4nb>^j?&*<b@($oiG>${1T(J$OLOPn+$]GT_M5x0+H{Cl)$TnBpPxG#zBHNB'{nhsUgg/&O7$ph,GG5v,,4-Bm%$[4C6]Z[V;3As:1cV&{<y;
}T*/*3>thqk_l9E92MlZaHt,{3.XBb(xxERG`C#<9cT:Lvdlzc09YDSa4;oF)_#qh^g/d~XyfrY;z4H>4nV>C29('82`3U{X_PV?UqlCGEJb4?;Sv$H3uE,F9G&DP>B$j?'*8b^d7ts[.ae`|;DFPhPQA4YtRp?qxFmL3}DJ0f(Pu?9)tysBr*pCVh-'e>nn$.>,G:||}*S{hMziSfsKJY_^NpKBvOl)&'FYbDnLNaiy8iyvIqS/'FuJm:O:%Z^e8GNXkP?eew=*=k9P5<hX)DwB=lSfM3.=hr:x)!:cnR7%u&stV-_-KQc?WkqCvV$F6_<pv9%foUf&slKFc)(_WKGBmp3==oGE1tM>){(yCf2*_4xE%R#lT!Q=ZZv]Ht!Iw|w;Q_>}{<!Z]$*D%$*KT1UZ<MMNFtY4M-+h~}BKzXQ>5)e<am{93*dPFJ7HqXvq`u8r)>k+Ng195%zG%NlR)N]Rb*P`X^7~zuRRP^G91JkY^N27o'I@Jk!Q?*^=2~kXHxa%xb@a9u:bp/E=^WY|&9(KE;c*QrmwT#mV3%.upxZy_!%wrx&'GP`zM$Qt5_<WlG@/q<[)93{_7PfU8|>`7AIj
8.s_H^TZ42ijuddH@{,m^(F4;[hNHoH_-?U10JYi>T$]GYx@]|9PvtMG73000]qgCO](b*GPNM&I|oG4MC`JmJt=UEu4HZmBJoXL.ihJ-RaW|r)I`b[c<+o86#'&U{]M?I:&CLn`&9_MRI}DDu>p]+{2J?D5(z'q.t/KKes'?Dij^2Sk(lOi]f1V~c_Y5*,3cnr<Mb+pRAh{cK$[jwQ&np}|<nn^yyW)bb/ak0AQ|yz80q.u|2XFe{bt5}d:UFLvYs{g]jf7kaz=f87O}{@.<D%wrQ?<EKS&^{lF&Wsjpbgy~/p~2=WB~8(q3W)9@4Fw$i^eb_Rk)AD-23bM5qM@9|8-pkC:mcpT'C{IY_9=]Cd}oZw+tK&=ZRaYW1G`O'H)Z7S)/F+|CM){'3E{ofjA:<8_?wyJySEb!^xMAngDoT^[B5Es1)&[ig,+Gsbe?b>;2fv.tE#2s%XVr]55C^QSscca#vusFvI6p,s|*{I7w,z:[m#)nkR+[(f6H=>jB1f(.m}xOj_K7pf_:Jz]<SNzY)h&A*fIQx:brL4blA]C/&]Y4)4EWUy<sBfi)1(y-C5dvg:==^G'7?gP6!'p=kXD,!Bn
I77Uu3Z.b^W}NIsK^x`lr++}9-AH%p-l~+MqXsZyda?Az>2|,cQ3Y)rx,!F2jEkWf[ht]g)9/fuz^_~Bthe#drT@Xr&>&!+,(uHGBV^jlJukR?b~'G[t{_bX*A/&+W01XV//hZDWy*X.g{.w8BqshVK'iGOQG+1LkL.cmDbX_Pv/M?bwy%{n#nE)JgM{|6y%4;+a/gkE`RPq!=7o_4cK(5c8G)f/E;w!RS8T4lev1WW|lI-6*C]A+IHjSAt75C~&SbS^M:Z'LAzq>hL?gV~KJG%DyL-i]'oX;F2~-b4k|?yejF)-[:JXv!l_03]9.g-bx$vmChmC7~_PbJs9j~.DV)AZ~xLl)UfhAf3Xjk~zMt&ZXXp@BjnCZw<tO[Yaoi[a-Ni!3_/LwT?&;QMnhQ}2}exJ~K%4wSDBPKi>(^8`JwN$+'%uB<$e$7MEfFXO(B2cnpi$@ixL69ZQ)f[9mQ9!dT*|<hEhk4w8_KTy+CxZnD,lfi]-_Ob9E>wP'3C''<ZkM}Z!w^9)^$*ix-*zuJDi[!2|l(})AtS4'H&<GubmVnBncXK-+tVgzzv7Eu[L#x<LpZV~L'9J]))?/rJuCZDOi^^`
+b>e&W+#,#^4bP7z2)</:R+w=w7.yzE*VYou*k8c[f(5,:hqzZD$Z.#*641~~mz6{<|WWB3AQ&wTCz%_i/.AH_o2`<IJ;r6to>SUpJ_b0~36/q>&a?Ot3;|A/5o6/ePV7C/ucsj'{g6,irtmrA7>JlN+dy/Z(W@9+lC1nU'&[CU7k(uV#hL=ko<!xRaPK5X-]/W%ofb#9AC80x1Ds(';nhOas&oZ(7.qT>v0=NSROf4`0c4c5f<t+ER.Bl$bmysIZRF>v.KQsCMK!UVkyca,UIW3^0ZEyNK.me<L59P+s818jLAEj7j^J)AP!$UOf1x1$e;a9BaZL)*<ny(2eI~TKE_cmjR,i[%J(.hs<)u7GXP+;Ln=8K)Ij_7PKe[ms$cq9_@6p_BrhNrxal.,c#6q;BDU3z3+RmIamyfm3,$j6|6BXPU'/zpQ!ca'UXM|gUFq`lMZep+eMA+y5pi~C@h}U4}]q3^(1lljp>_6wE*b%l?_e+csm@H~,+}[<tDoP1NKp(:/P)#h9z:#ao7O6&)>p5o.{<>bhN/S.=|cbJCt7@t4/~u4?JPV^WkZ!0%tOJ:m1&C!cFl^+>;<6y+i>&S,08m$
+2Ls*V2'6'bBkQPH>7B|tJc)ofJ/3`TGDw&P!Yd$<-Uz2%;7ZKcawMA2C=FY;[jV[tF<X[<5cBqDGe2i,Y9->E0E,0m(vM&Tc;elm!W@q?uEbXOs$(pz&jSRj%FphNxQ/8)%)cm`5%T'(!_c9x0kwQ|cs$(s>7bA.Qo98ARbr{gb*_W!2DfntX@|wA'JSQW{H>ji3_Cs4O,oWgs38a}W_<|Y|DWZO=}5rai.oh!T18}mBV-:?7,53&v$Tq]eXD#$7IjV`$sshvY5@f/2k$qqDHls$%]D@BQG5jJ~Fefd>`V[pT0;^>tj@zR<{dJYRiad'&po'jwA:{J|o_ahP(}f#imEg97S/c>@(<BBd.@#*XPpq:!B@MuMU,MY]4a[gHk`'cEYOHv{Mz2JUFxgQ+.nC[(mWoq5fQ{5[VG([%Cmf64/aEW2(Yz,C0?qEOS5a!N=O)+uafbem$7B+IsLF-A1#+4xrYzqb)a{c^*zCw|QE=iuk?BP(u!o$KCSZK2|xT>|/hL'n?g}VfQiR1$[@5CbVf`{F65!^;dm+nEGv^0X~/g!}`k7:!'</6vi*V^LF13e?:Uyc><7;?8[WSK+;bcWsZm5
I8XB0nsspNoFNL_)WYK7zF]|LJc;2{}?DD{Lv?_P_?vH##fn;IU;<VKKR={e8g3z8RawgDHyz[Gk4oFzdW8%=.a(dFFGuA'(?C=(|=O<m2Q@N|B-lW:d*.RWG_<n#Ug<o4F}WFXzqSvj_jXlN^=/gB#5#v+w.sv,iQaeVmQRAZWUDhm)?jbRZt(k]+v~JV9Z;}4*bM@WlER{9jY0OthvBiN$F.-S8MG~9(s//r4xz?[@-fW&R-+?R8^j`_cr:K_AEE1IZiS4%tE!C@r-RKVnfZ@/>A!,-wp'&1WY)%MukAJf5Lh]9l`0b/N0:C:{gR}tXI8@ZQs23InA.d)~?#c06$/b1C?#pqp`54J3l+<Yx=Qc0KTC</eW]`^W3f,D.yQuVk*$P9d:}jjxaCmMcG(T4^|'4atyIoa,1436l(14%=sO`}SU7+HFl<b'9xSV&sSg1sP3gj!bBLyi6^Ywxv^W/q7geqYGHJVeANKAui4]VvajN83e'-*{5q_jdZ_z8au<qZ=qW~DRzo]^Pz;Ej7f#}],21)W1>SU#*oNDjZ@Qgcz@t?M@%(4Cp>:dMcH%ShH?QgR]&JV8L:Qjk5NS$phR|s)>
/+MYoeJsI&!!.o:7r@38+CLV.ea6tVIQ.@tiJ})-&<2[Lx+VRLAqYuyv!w$101guYe#LJY1Vd5#a7qdXU=d+QA%X^U)p'3dYn?@Awz[%`gsa-B#z_=+S%'z?J0QAq!Sisgvp}jSYb&&&=L?2.TX0$k=b4A5>@$Y;W%+Y-AE=fq#$yV``^);b,I<+Q6@d:_sp)K;~,]X38i?(R|aed3sb(hZO6Rag,oW[`F.f|=xhsaV+kTM)-?!W1BmA;L*sYQP5{L{tn'uVkLVQ#C!;!&^SLQd3WZ'*Me4WYOWcdYW.i!GDB{WqXA-<%qxY{-:$/KapgD6)OhL]`MS<N&K'6fzLZ>EN`X|i,d2P[65kyZ}3c743tTf2Ph5.2sjWK7|dE3`5|oB)SLUIiTdN'>,3o=_>H5$+Qb*a`])2KU>Km-$@V/8+*?pi{DQHF2:H-`TUz;LzPKgqxn<q7Z1;Qw5Mm2ebj)P}kr-=5Lo{/rP`s:>b:%c0!~]lfa)d8MbtUb(hI=6//C_]`Dd9*[1X#ueqlbvJ~I;%ZlGO7r.#>7c^O<@<V#{!3tZ-;$bR@T%qw/H[`2@#gayo>$oWvx$`|p#mS>P4GtSw
^165+|%7ri&q>WH[UJJ/2HHBIKY!77fVBc9Gk1,K)Gm1*m:$vJw.n1(`}k9b`SGoU.m(^~cgm_:QC6Cx9erN]!I[XL-TCg-^^}C96^p#IFuRHC]0DALNFPkx)GRuVGOW{s%%QmfH+cBCH5O=cE>Vk4J`#eMhWrF$^t{%6|WDX.ov@6!Sq8S0x/(g6~<.GIxz6ooj.QBrF},_Y]Uk)}!MgHg=oQ+pKx,>u.UQ[zN,Yt]1-,xd.!p^'tYu1|z9k.-4kZ&a@6w5>><fX#&$4AHA4RLIIin{GR{9pffW#ixww8YU%:jBiOAh]9sKI>=04v6`;c1S(gToBKGP~PyC;C#h-im?rUs^:0iE-/!Ji+hxP6_Rk.4WMb#&KEM+5RBNIwDWVPm1,D8i``%[])`$4f9~9+UfHqV|Zm@}6*/ye(bflb#0hC%$^CB9LQm?>eEFwf_hA=kz3+9n[&Bf35hz!Tq:&.Tulj@0TJSCI?JobWGP,;$qc$t+2Eiq4LF/QD1[%w4@A6G(]v$&]<vRwJU[.KGRx]ATaIVvc,QUKFB3X(U~I&$2Fd+ZY50o[GMJbEjIU4kL,GvwsJM0`ICzkn6N%0SnCV.Y
24q$m?IdA`n%f%iXz(~8os|>*4})xT]$V7ft[:33BtBM!9UIU<~6QXk:8p5_66elnza1|x<9tO/(6d)eVun{DKiC8jiGr(o9IFM~.ifKEkJr4s.?TtOhC;BfdZ$p'Y.vbYN_PVY;&-]6dwaG5.*r0W;?lZszV~!L+KRU~Ngy{]aHCPR_`Yy&8u{V[YvUUAh(}hpOEiYg.K+YCn1TD<a@~+Z?tT>~+VXIu+yc^w=,xOKv)(&_ly5A5m/+P(EW0G/o7v%[?w<DqF67LJE-T9hKIoxu*kFFm:31r~&K(k;G>~_mTVR6mgMhjDpel;*1.[#d01oSl4i/H1[a@|~J&Bh[uRcM%8W[~0!s2tl>-BoKNL0rz^qNLf%Y;gA68P&bucP,BGP5w|gI{rmy_ejM:TeC@]wcLO^92&0H?LZDWisA|A|wW+-tn_P@J,9Lh%&fqujiuys3w.MA1xCR+bQ8O^!wBE[Q5#!~f@%^-@,P3dV3iJRkX[?)`d*kc$T1}TdpZIEeM!{f'{4Srhy33a8n7)XY!FC3lJ,j=:xa0iHYRS2k%@}dH&pT.b,VcUqh+=!ocug3HHbMevWl{>N/wnI2Y~)s?Ec#
4?^Mc+?+pI]!UuO3:)4=Nq.hZ#Mj9#jx(f-@^=ZE:@g=op|w?pw8n,=_BDFTK:mP5DJcz6el@p%BvV(uW6E<?A+1vMqJlTqFxG4]]D^~(S1XwV]JA}hnGemPWuh_tEw1%1!drbau+Uu**Rp>4BTQ*pYtyn7+8fEb9>X;l])%Boq@ZzwI1hn!8y?[7/jg[/}RaEmDO&gIc^Q^.9BD|a7xZ5<M8lfe*$SGF-x(>IHyW1dn{`?~FXmg!igW&x8Cf53tY4h$M8J[b8RzV@g~'08)(pSB:F%$b`A#>FL2n9!n;V_,wQ`Lm/:=H`f0)Bh`{<*_iBo~yEuJJo}Ax&[N^bic]?_=>GlRQ5S>v~3nxQn}sfFvn(gm{ARF2H&er+.ARd+eiw5BFG&B$-jRbe5tH=K$3S/M%W&K,,w-POs_vWZ)3XIh9wg_f!1*H^yW*6hW/CYi~`]TG8:J2ZF2B`H|/N~LRJ|gfDj/mWuR/Vy=H$1Jrt67<'xf<xKZdUY6iI9p$F+Ks0?,+F~s1$IczUEn]p?1*M;)oR5>9I,tRd&z>?$ps)VxR5p}60uc@8dYzap-_V8fm:U_aKJ7a9$uS.z|,LW)ePU9
k8HsZKke8Ky8_}B{98.RzA73OE}Bt+`vah'Ams;*u]mjfc*QNEaAY3:E$#;}-T|X/;9%K/qx*qG5c*(e21w5yhI?}:z^8Hy&u)?Sk;K|SL%79Z$Kt]A4|~{du8fzj=LSQd^Dx.Vn-_>}&$0MfL{S2i]?v7S7uOU@[#-cWJ`q}SJMVi?~HTiV40RS}E/Q}&:6uGEpL3(34OXmYx{:&rwd3],{MJvZA2H:}:+FpO.t8|e^IF]R%)yju{4o.QU|nV;6)R~[6;sUOSaWJ)TsaAk0PGnf07wk*4)v;VY;Om~$$S#m)9CGTip0VcCyrCWz2>6&8-D_-zq.Z'hkd$05hSMymp$TJ(d^;Am$~7+iQ6*-_D18RaTcg*owBUc$6+nZjJ-BUdtZ+([Ua8,?hY7YUD_^?uS<RXE}LD|R0w0^:GxONH@H4U>BF`M(4df95ca_X/5`11<nNj7esx|t1`c-S^C[xkVKkEKQ@:%pzPQo_x3sVvJkwk]vNO^?EaDt%Z/,5T,yocP_%+aV2_}Zwl3g|DUn8bH/RYHx=3Jk|[}R=Nqh6^o(?R^PG{ZR8vm][2I5-0a$<^P?9Yti&J-Xi;A{-`8O{!Ha
l-eEQKbs$u`$_HFD%=EKG]rzE~``{yokG]?P#_*Bm/~yWN3GVMmAjSvnrTs;r^<FD0[Yk=Eu4gp95%Mp$IRx>#?v)_Cz_sa+br`8='Ub5B'~ed<@;z;C.>i|8ZWv3$Uv7f#pve#im8DMR#dL&|xRO=XvVC_VzlQqfuW2cbR^@Aw%5Mivl]5-qKpl2X0SW6|cZ*&:XB$U_2PrjlBd_LTg%z;&Ul`^AyVfT}^?%uS>hJcB95aQz_!OcvH7P`2r(&RO'u#ed@md4l+olFQYWH6e,XmwD.eB+PWwPXkgclV10_eLClpGy=cOX>irWJJ)y8NuLeMJTjWja/>Wy{3/s>kCvQ8n7+&HM$RRbq}BXs1^K'BJ?XxCdD-u2SN:jpc2'-gIztgol^!Qf}mF+&$xlv|lsZc<o,]#C*b7!8!CrHZ{8P#cQ3^pv#GCD6+84{up=W(U-sp;_A.{:U1*6u|d8gMz5xyqPRs*u$4Q.kW0Q!d`&3-c#KB_&WoCJRkwiJc^02&?>42IcOy+}22re~0[SFzNM[OiQ$OYLcw=!SfVaRF=UXT5}URu#,FqY99F&YdiPBqQ,m&qURXfqY>.V8S7S6QTDBLF
?cx)AI^PM=#B/3Vn7M~<&</ZRm=e]E8[B,U.#F;Ks]J}{g$@5.xEy7,W=4up*@yxeXTcIdfQKOh|.',7'i@!(YW%'d*K:c0&#{~D+l#630[{AOHSok%3i3<G$a46a|G~?&>8lq'y!%IeDwF~+S^0d?s:)K!}!y*Z`!z-E;M9#@~=tjgyfG;0l*:hf<sAI#vmF%)p[/vdUm`g|/]!m/&I+wLah0y^w(E):n6D'[-.%^@zN>rQ6(%=p%4:;oG=^xS,<34-879lx3Mb^)C=_TXBAGdf!'2@J`}q>CbAUdE3sv[EzzOw<a>X#Nn08prCxQEIagT5sJK/[K`)*CT$;{+8/Mh#SwRVSat?vy[xXI8y-$Qo^WScaQ)]hK,X9jS,w9ANq27B237Jp%w?k9IE7P{w!c-vMcZE/U3kBAKrj9d-0'nX{Z1JErw?Ab+<1`DJZx0rLAtkHX|+:k>zk|ztW-{%xi>.J)*ApQ^uU?=;zs|OQe+a<36k;88)ND%3z~ySTS8c6^8ccRm<#6Z[D:OyOO.7cx%4S(uX/N6+C(L1e5_RGvuN.'[,u2nogZSJzZ;HBP7`uWB.>0j)a[8sUP@Q+H0ad:?g
{4GyhJc|#3Xp7PZuU0ki|i!TzZ;yDdAy[+`tnjGe19aYq2A;*OJ|;8gOeeb&^ZTbb/:R??4P]<CN-zsO[5xt,,vz%+f~a]o#KFpV<DC#lf]&[@b,iWIF?'7jVR5_iuk##+Qs+i45]c]9s*jz>]IC.x'yN@o5M32Vz'K0C3#;pB;$'g2c(|^FY<I7{IDWL,=QfjTi?R@58'>r,Wq!uOi@r-9T{.O]}_+mwl@bsK_#pdLhOuWAB*>?kdt.4Y//dUV@O}wl~G{ymv}u?|0KO*_-hPEf9$$'j(gBRcc/?ZU[`x#QJ@ONbW6hCw#Ejh;*5]CNV$SC}J=P-c<QSvT!(0PxqUzc*PWRYUCpnkEztnobc1dMl[_4`lI~}:T>W<&HqB+aBgemQ4A|(=H+rAk|c6f,-i)+nE[s=5H<|?N1>FA+mUQ6kal4>C0`GC[6c]vHkECi~m*w<V)WjUx0?nf$',_u/0.}Uq*nrter.JV6+MM^:L6p:[vXQH~#-oAkzP)Yt*B<C?/0r;To8[2fzkP%u[zLl2BLGqL5EI#+y@R$^jVC#V_x++RS2qP:WjvjPLzcf-vfS}_24J95~pr+Zo!j4j148Q*i
6|j8Px;{h~U{:Z>6(|$?lG<~t}UGv27k|uN7ar?uBb#lmsy0udwW*9K{BZ8?3/JRON1K|URr`kP~&Z4ZvP+d3Q|?Hw{c{x93CO0A9nRLl?ojaR<=A%S`fy/;y*HB^we@tCzgs=U_=?A{tDlMk,L`,`r5'tq0&[DRqHt/S[-{a+RtLqyB:9y0g649xPBUQg#;R!^T7[[$|=J:9t!B&l*sR(L0)M7cR6EmMbfg<Y<reLnf#wMgAbZ'%.7;()CRjijS9Z8p9LJJcr85c+(Vsk`VXlX_'D*w?[)pt@Z0X5nUS)D~<:wfMsx,r-yQXNUF7hZ;r&p,7,]w=z2D<[I?Vn#Bo;(23)7pn5!3;6i`CYGt!^qM'KZkW7h$Qks)B!^{@0ty$;gBG%rsUp}5Dl2;cF&`WIa{MQl9K|~5y&wO&t$C-wa)4_RDhz0REtnfK+M!EayF4?UTzy$oG/K6JBLw2%sN:z5W@Ep3JiO{U]rPtN-|`&M=#e!l!cEz<=XC$CsV4uG|pGCtx|5yrOej&gbzma#o2F$a=C}mD'YzZRGs~/XY)ES+VRTmWxG*vczb<vQ|*'c[&_I;~XR5z'oJh9G?v)F)}zx(
LozhY._)vNIu!>1?'w>b.HpMdvB$f*m`$>8tjrj?]%P4-ys+Gx02*88>ahdp*|B7]+@CT1,5N_,9r)B*w5JF`aHcq|S3jI^|1<g*)I`NRk-1~qxt0<gt8L&[pvi='^qniFy1qyIO|7T0!:2^e.VTRl}~#Q%fbK,.e?RE3$`gI-[=-zWMFLh<Kh>,nFg]~J`n1U>R6!!qV(F@+^|77bTmz>@2dUP$Ej|Vg<&/J35ZhPXjy21DzRgBn9SP'/Fh@}Z/NO=3yq>0.&h`mcux'UJD~lo@u|Yn,$C}K8B2lx|cE5%bLnbN$)q`dOPs$AfVL|I/zvJ)-He^#aQj$'?KjuUMijc#JT,]^F3l:I(-&SfPt4f!drEqPGyY`?:OBtb8_RLY;P<_i+K%ycJ>z7<$eK!j(j_|^m.V.P}GB-JX'cyeSKe3@EC&6{}-<b[&fKzj<TgU~P)/klT*>k,_j_*Fl=I-X#-Z,[J`S`_zZ&r%4X}ZP>O&fL<r(ZuOHvyYKwF=}nM0GKL-Uj[}TJrBkbS2xc2]=e)~`e[K=iWKC7BV2xj:qj&Uvw~iUF~1b+!>A-bd!w<G(p=Nrj>>r5WD)86s60Flmh2-
*5sz?O+;JV}m]C>H*]=mo1^;zB)'FVV*:Qi(@TK-^f9^jS~WTVx5A-zB=m;]si$UlHubCJ,aHl;>HqZYaM$N(c(]JE0:{t:<q(4Nq#3RT8NlzQZausnq>;B-/4GiRwd@=*zVA6T]#(0n%L`IC*XDrzs.paF9x?>NK-Ek+hkc3b<9]I;bs|4OmW,NH'G)(JgAyeDDln?x7`<_0{9%_NLRA67.:maqnHDT#5sjl)qiJ4-_~m?,]C_y^'~u1B9p9_#a'9-6^RcW$0b>2_>,,E8ywoBOoCKKlha3)G,Z?OxmI|-=eJi3tGqR2H^E@eIC|lE+'3w,8KK)[|y1&,YI=t8rT@kx^+S$_k_d>h^uX9vZ^{x@dAjfoLPzm$#^l*PP_aT-aBB{:?C>R&Sb9'5=iXSO?+vQx@(A:4^tl2spNp,v]fMZUM!^5{6uQ_e01.,e%{3QaBAs:_a;$_8ZJumk|:&~QFsO$fGE3#W+nA`4q+$x`U-0Y7GrvU{'ccTJ.Eq30xUgU)r'(K,*w:sZ`U`}1jqsrjYwv`<u;*Tb2L0MII<h$}[juf]uCvZ|a)L<'14;z:GGVB%'P}uQCLjPuFgwp/w'umhQ
|v9}L_5r:VlMl]3s_C?iN]DS@|7U;e/-MYEX7gp#):3oEujnGoHY2$@242`t-MDA)*BMq[RRwzeZufm6;vY+>.5ts/[R1-+b>@DndvM`?XUSW*w+FgJual<9dl/6U?j0:LC[Prj:tIFp)n)&]k`KK{0q[qT*+)%x:.juOS;CH~vNvUo8%qx>TgGkA6?MAM-k63^zUxfBe0)1~jDDZVKd{HQ.'YO3_CVa3Rn@C#iM;0$NQ)gIb>yU94sPW5*;??;#,r%kYCvv4h[~VFV1@R;YgQ=:ipk_^/kSw||Sop/x]N^R;lDQd:^J6JS1d<H7Y$Z5@Sz!FKhGoX{st&*5}jI;yQNn=t'2x>.g/+Y2e[elA-FI]l&`9ZS~K8@|+9egV:#P;a[E2>$!$|$SrcOg+kJrL/L%KxDLUS@/ToweZPhvl0d~)Nm>WBRMI4g`86{992O2aT-flD}n`)^05TGE^GdM~dx'qUunarr9cs1Yg=A@~'}SezGdFDNs|Y2G}ai)c|Mus-Ko]-1EG)/(vC<uHN-a!g{pZch+#ia/~W.cNA.WE?.mk^m-=l$!Z}K6fL8i^o#q-hB<BA6SCI/y:pVbC$i@8XO0
_gzGW>jf18&{]9{K:%%&;~VK`#WE|{yL*[jRr1s3,4I6pRMO{j1Wo$D0AhN{c5.hg@15Wx_;se1(B=ON2C^o9o{)8,K~V(n,+@,'SV6_wR|6P(Ay*-5cC;m.jy/z`RPFWWO/{'*!({h)iP~.RBF},a2@`m?WyRPfxw45lY!bR8<}CMy2TjE;yHert1A1pZfCi(PD$Zl/]pZXhh(+Z|DeQfuxhZ73HEehGNw@~+7e0'x@jki7JijUFT~E00WslrNAb93+17<v|:z;vU7?n>[bJ%4%J>j+q3F(zm5S?~qQSmRHN^:6A^k-V&mz4M&AvjB{kUu^8!t4ZPn'*+W4%^$^eiLBY3P32h5HBj.Jv!G)'Z+w:t?_z)6k1tBY*d?W6rJ/Ljd=6IGf*V<{OKk;1m1q#VKsv}Q@K&0Op)3YCO?[o34i0+ypdy`?&R=@_RpL]h@#~q39}?/p|z3@x*Yf!aa;%f%::f4}a,%H)j[BpH36'Z29EHb'BnV|nD]b0D_-#)v4y,V5_s!w8We?E4P/ca<:PHnq6hb%-Y+;.^,d51vkVaB_[g4VJ:yck^BGthoXTVnq(3}I|Y)B{6:x!^yn1hm|I;`@
ps[Y*:AK$kmq!Q-U.:I$y'/u:B0p7.<7/eAD)Q,(L>}x4n,^'q.ri9VXqAh6ROEC@(_|`-VsG)Mm_1,HC+G4[[]HDZT00*d>$D$Eb4dE51TSaMovj2v/,jxzgo$ItMv6jV`$dC.`f0)u0}AJ[n<%T8_m[K$pY%jkudI>{UOdQ7X[;~$[$AT6R4-:V1yWQ!58+3o9gM@^JajM_D,BkJw0Quv,;DVn7QJ-G*O$vPl6Sq3)>)<aOrsXl:|rovndE!.Yw}G7mYNd1m<M$MX4ivvUj'$6![b`[QV0yyYz&:b05TSb4||&N_~j5QwZJ*ep[`Ax$c3aJ<o<}%P`:mhQ:!@7]XJU^qGIWH@xOhv}=*TIV*2f$I+]!zz*Xmp]*,yvF${+%tFpPdD3+xCG8u(ET!^zuQzD-;9Bukcv2!.QR,]#52z-N|!_P+Ei.},$vS3Ay+<[_y&P!u|.)%?kK~5;d@4z^xb@9Y21md=@8&EE-AwjNO#P,Wd4].6YD_UYT,LXjdPrwe!ZB)[*E!fuk?`0%xR6krs78s|snp/6STH%e;LI;%,P)x^maAg)@N;z-5>Cb8[LB]oZ1k`L:H?iS!m{_+(IK#%.
%/|p|%UxWNU~[0K]P}W9a*w`=9jjOd/i:_,!~zB#y<){`4}[Q+~&:;Lk88MU4;ShF.of.[TqA{m5@nLPZ~@Zr,rI8V6dfpQ83Qy5h|^@>z(@K<cCOgoJ,R5LXZmRW4$D#@##8FYRi!QnK./7uh+cKFMW]5obL~s(GN]oeM!CPkN78Ck|ElI9}0Tb.Z>MTW$Ms?^fP=kMN!qqC*5-'2jUx!g)&g:o:V1[YyzgyYb$~!lU'|Z=Q$>(I017^;x!rGDm#*~J>?4R,Xsd^Kqr*~BiY0sb.fs3.}0&FtY/s7(3?VH:bQ=;)N_SIm+S90~C1tO7J[u>JR~Kf}QiLCi?){Z'ooY=,q8Ro:qQpnX,ZUPCP:)XR'Nl.I{~`kD@_L!LPU{QRF]Ig3);1=9Ds~Pi7l2i{[As(Y^pcBG*ix]W:4ur+-gKrXnq)`v_;~nIi7wCMd$V@|1d'3I#H&``%9e&4[t5N6O&^'1w}C&E<FFr.f%9EN:,tXZF^OYaAntM2CXaG[r.R1M@<Q_WI<*1O!_T?JL*#Mq_J4~ND#E=+CniYZsFiPDgxw91{[(|E0xtCc7WebrTCHq!!nr,Fp3pFq1p]d7MsQyH
n_&`S8beN=!.jedtGYn2B8AOcu1~n.;>su,e&=w^fhVLA]_ZX>-V-05PsWdRu:PxD1m#XcUuWd,[O*wD''tOFwK;|V?~RCTc(H,6$PCHG7=g{uJF'U+g_>lCO^i&[$Im,INA_yECEoV@C0&P6;82/)JEa32h@T_CBI5JF,Sc1~391W*.R)A,HV5(o3dkL%0:%H=~@=i@l*;Nrhz.,:Ig[;ox3XhQLBrN%[^s-{h9g@OxV}b%)V+3YJ{J-`}aEdiTIbRS~3jSklQIp01O;r<[=wZpiwxl,!lOrEKBbVs'<zqM9Q[J_WOlkXXPBqx4:;sH0/_T@juEA*x$tVDM9-G!ef{.xb?Z)%Sx3_hGtGLb):}wxWQws?b|s{{,=_AqV$$PfSnV/9>E(,lb9#/3Hrctvsb4PbO%:q^zCBP!)_{r]!6$EE@Vw)YS#]Kb<.?m{^UCTPJUK]WGJ62W46ilT6xQV8J~%-[b*i?13R^JmxbQB`Ty!J(O_,w(qpTI6@vtV$eOcZXv(9OVO6NKKD1!m)%zh8ri}498a`qg8F]O&8!:Rc,D(3PWx6|IK{gD.mag`#zws=&vf0p%zb-ED^2iH4BeDcmM
gjFM^u~H#(az.Yw^%NmTwID[(CdNuG67=_;'MP_92~BSxs-eaNO+J3<4w{d:;BERKjRSdVFV[lS/q0vN(}08!b@WM${R_mQ5ysig)AFmo`tXW<I-)t$_Vq-r4G3Sp-#|92@(CIGa,W@zB_Yw7xpT=[Z9hi|a$~=h5[]Ms2UBr$Fd;0.HYCIgKQ2M.pH]L!Jx~rh>SxySq0v{`OeodVrgf@g=J-CfVo&B#]y?8:~+3Od5V~SEEo)?'6Cf&#9Pfh&lf-Pp@J.nFWYmE:-+gET:>*ey/5zEl,On+TPrSe`Ans=.%2I}z+)mA>Fy*oM?2]3TeTN%hSe:9CVCT;OM5<A3_/E3YYb>E=S$x'CAv#('A6.BV,hDJ$?}U8?.K:<q@lr4'=24%ahcnc''}5)c(nFo~Ry8C-u,/DTP5E|I~?[{6SMtt3fd^8MiyX1l7}s_8UZyOEG||HWJ%+[_u_J|PkQ`*I`mF<Hzh5]TGB*=5kKNC_^TbW|>8L2+>t3dhs/&{z([;d2ta;->neN9x9`9ubMk'N47Uh^Z?'d*%Zya6g{8@g@90Xf^U6lRb`qV2oRs:ijlu.-TU/guucp4v!))G;XbM9YY
5}x+~:?@vI%h0?QU_c/#9$nwQEZ8AAnNQ|ODOHY{Y'kQ_C;pK>3M/.}(hV$!mdcicv$pkZTP2-.DtTAr'-x+eLlkh`,YnDBW-u1qK:lCe>Ve`y(R&m827P'cd$&I_LbUu)N%hsUiLj1KhFSpB~@jD<O*=/.RKgH)/U(x<hr&`f%u+?ehVbQIa=>c*6wT?}q#UZwQ@p/@D{v}Od:WiCnW4L]X`-f3f/rNI2FkMo@Wf5vvqkQ!8jpZxM4}M8)/ZSAHo5_fKEZi{9E,`eLA~>os7K=,0Rhl#xnD^0DNdS-qfd*T>CK66<i@UPv/[>Lo5^M/9,}AU:4KTXcW~<P]U!ekx;6(M37oYm.>dthx`McLo*wnPFNREpRW]Z}h5nqI;[5&0%N?{DWb<wC3Ncvu(5;|JR_P,JRF`cW1iE;eMnmp:7b'fIN.)eidGMq''c#auOPfx]|rO1cP~_YYjq.w.:nTkShT4{dR3B=>zK|B|3&RqV-2'pS|&l6a%5|Y}s#gk2Z%0u7Pll0i80I4-iBC?C8h`JJZ^{?y1X@o=p]?L5L+_<Lq*$=og(8c*BV5^]=fQX>8ilZG>Yu=]SyO+;[lWM[EC$FC
NB(H${f_0d2hZ=,Q{=|R3qte=2zY{tOi9_m7H&v,[(D|4#RL@Qo8<s~jqc|L=t79c5)rOw&T9,&s/.hZ(!8)%c9NaFY4*_7EDIA7!BQMLG$Z^B$n=23q|(2p(]!z});9wy?_>NRJp)dwzBN5fk!v{:-iG!]:7iFB.b*}Phj+7l_4NC2#56!=z:WgMz&1eKO8Z`2YF,RUERINjYVJ}|]/K-G~CI*ep!bT%wwg2a55sI7/w@s4-ST'@N<tg_OiEQVsG.1`^@!3,gxFW2rQjd'd5yHhyU}kjXKihPL0nMSXC$sRg8>|=p$6*dt&VA'+W08H/nG~}w#ADiX$&7Es,3j_Yf1DTgX,gCPpilGGZ0Y;)1+P?ZRp;y#?E(c%OkR=(a-M3dmKh+=tv7,`?O&Q,m`v3$!::|`L5Ze|kE2E7H13[#)?91Ol#J}=]shi&xj6D:2b~|GD3j1{3f8V|$0C*g5}3rz4`%z{m.&M$5'U%0sX=@!6P[:;YK=tTBJ,Vf/bg-)zp4mAYn']Y=X@7JR}e*K>c^m44{1,#NQ%T+`OKE3E$Uw3_KKG<f?s9I=?tFqx<<N#yy8pS5zB#@/NSxmK0CWntz^#
Ep%}eq3nFcVx,m)7]i]fOIdw,Smx^FQsHHRsOR|`,rM7:.(Tatc6i/l}^pC|u@XJ?qmH#CCeX`Bpg]$9_J[!:t+1C0=wS;h930LEKM5'$t?fWJq7l9jmaN4,Htjx$'${P!G6&d7{I*LkU?u(=)eXAS&X1P>GBKgV9,RX<SS:+BrWsMwt#W[ZXDgtvY8'1wC!Oo3E/tHP8YJ]/82Kz@upR@0@|7X-<Fw#UKs{ONT=#$dPNBKl6HP=5OyUv0G9?R;:46nZw8TsXugKq5+yG3;c=uk0pBA?~&pP$?[~n-RE|6sH;LK3[YruG)&q+I5.i,'esDBt?&a5k0^[|`(Uu0/YUpGe~'80QH8^Rt3k>h4PRGG^`FK7!L`3#[L@%#ZDeG&Db&UvK9A[+D+2Z2AhexZmj/d3O3Na{!5-D.n(J?hB'HtWL,LI@p$09>L=`VT4e}bQqS:Ze]L<{^dRMj#'e9C/-aq`Jc+Q/}D6o'Kw-Qo;:oFlxPG=Li[%<:5RS'xE='I}=F>j'NPRu~@%wX)RlyTe2=VfmpoA|jz~xM?U>FgQbT]4ey:Dp0)LxYkh+0z3'U,;TEh[&Q{)Qeb>*sS.Y**LH}13
5q%x?(n$u3^fv1-S97qT>6e;zC|EL-PE&6sC52.:..RA%c(aKSX]yXr$HmojLDGmJ=}ZOJAr^s9;obx&V_q]4WwXVi`Z[JA$4)iU|GBst!2b_hO?x)f^k>:t3dK',RW06vXqCPEs*^;^Xi0.14=JA#t'Xd^MtK[`TUFX%?4|TK)B8^3PK<]kH:vZr>zK`a/CY/.^,_`DF}F}7>4NQ*|uT(*dEsAu(S`!:EiJ$F^+M?$y]^5d,>vP$N4}KH%a)CHwbH}`%G!j2Ptp?Iyxb~V>f]$~SFZrn|gH.HY5s';Jd,-`|KZ?[I6I5k{=a_}FA|(](_WI5i+`cKk^HPI9=VKw6zb}orY}G}J*t_beM79.AHtc80?z2yWIzu;>.ND.jB{z`,%=n?.k7`O*p:g!m`x87I'}};o_8iB5_H7%N<y~Zq^#_3.q2!|K+Rc`xUUR93M/H-7zhEhYzwL6v[i*)]nepET0dOW)~?JC'7l5.ES[,:|`v?<&T]unAv`?RV2p3m*z=cZ1n!^5t8$tY*(ORn]W(SQCr!.fT1&BKL`'c<JP8}HyPR!R|f5|G9-A8&vax^|{NXc4lC5&D@rmbv#-jLBM8PW:
vfLd[>K2~9@?gsD;{^KK%>;kfFpAw)`Y#lG5gKt.6c*49grK!}z8'Id>jx{,:~=/KX_p>N%>{i.<u21wzVr7C:fl0c0Ul[S!~~KFs4f]X|X^#yt%3xQ[~8Qc('D%;4Wj)D9dP+VF{&@jI/s;~pdM;Xu=Z{;e$dZ|Ywf-IHC}Z6PEcvD0_WJ='3%Y32lUp'XdbW4DbxHe9NNl&[]<MLMEYS^Dbch(IOXF!7,d_q[4g/[klUWWBXbW;mS[#y)nbO~W%Id8}D5*(z56Ra9j^xYs1XZyw<pJAs5AA&/jT!!l^Gl0yRe=`S5L8Q#&$=::?5^Zh'9&ka)Jh@;qhMA>@~;Rid+:]g{y21OEHBn5<QVM#xUdWCw_C)_h~P9uPi3cT{YxX:8{E!urphr>mU8I>PR^D;5+L}::mk1X%bQ'ef$FJ7]xf<IGPdkfy?FTQL|xmWYL|/CxFM?)LN=s#]d_L#:ad%0cb~BJ;)B9*RDG|>AgHRl-Rbv{>B5aKm31RGUl/_TN.{%%]9UxY+^aCiwABXOvf`SM/{OZ-(ra(n(s12jS;jz!I!^c<d/.F<ntkDWbdvTX|#/2RBt-dYZ0DG1yfl'#!'P>
8!S+7hBp>EZVM@mz,fh:/C[Baq189>_%ZDcOsq|l(n.9w&=y`DCUs~Bl,Q:i/;a(:w:-4eTR4.&r5V7)m9c2[TY1qB+8`X.t)`U9|V%XlJxqCrA&MI&]H==n#rkhdy3!Q84x<tMQXKB9cxKT0$~cK9Avm45-m)A`Q0DtS*N:0G<^8qxOtH(.JL}[7h-$c6KV:qW<Nh$!(sawr_qxPC/J:r}H`{IKQu8w~DsHcf=/$wOv?iJ=[YM^b_m74yY!Z6zfU3,VOmA]$nzzU4kIvq6j-zu)m0P/$,N#,g~h|$Wj^:_L6e-Xj@09a0,U#4)8bGqfCH}v}v]w.J>I5(d,kLe1?If7Pw>/kQ{4wUjB1r+Wu{|37CJqf+NrlGfyQo>m&4ZFb2fnu(6)/)(SGs72Z'n>5#aGXo2,~+8&^24a;8_t$.h5PwYsPh9~4D]g~6E[dJA{%a59[K2h&INjFwJTk*ox{O5^);pV~I#`oP%}zW$2sStZT{`BVEld&NqNG>ri!{3LI'E]eb?5|5M/nyeOH};LL}6OGUa:Ms@,Vc>%38$$!6$YK)m;vfs*35Rl(8(LbGV<00oy$M7eo=?._d/Q(L@vj<79
RBbuLV0z9jfQDM`~7etZ$@S'3M(dk-Sc';D8Yh%gVb1*T/TKowD{<>fvaK#3Ii,'?{@eJ_9F'*)%!8z.p%KdN-&muv#xn~vR([d/DufBH2;`q:BDq|v,k9..&n}SOh<s4pil^ppb}&Ih9J~0y4Oq;s4;]dW@,g1Qr$K_-`et>OsjZ1xJe6a1f6.9~S)UxXYTT*d.az10T2ImyDZ1um)d]9P.}NG@8id?n{D?H>]ZX'CEhzi^'CG+.M8+ma!BirS7v0F;YJ'>,T!?5~y3^`xBNac[^XRv$'p{MO9'H;DF'xi;@-x{wSyt;va}LAkE4^/ZQVbrNM@W7+Y'ycK,4HPR3XRz0X,yRPb==8Hv(RgL<[O[/b$KgY)2mPv2~(]e),|o17e=^]9qzTDY;mx4X=~GAUD)~uG>)MfwX8~Zx%abRg3:/&,g?WY*a?iwhw.o4#y8&;>?z>M`=_-sB6S^eVr#|Q}!~kbp['TIha62!T#*a~=1alL_a:NOnoAj:>g*l!Re&?odTX.s_58;-R?_RaI(i}!%5=nHK`9Hs]B_C8^RaS~?p`AZ&QEU$n'aQ7*JqohmlB)A6%($&kjXpr!9#6o?Kl19
7z4]?FuJ].x$J/@:On~|o%pd`'y@=I+b<A1%K#'KR@`,eAB>yk]DS>j:]f4**3XWN>rzMX8v.':M{N47$6[,=nb'p8P|.QgQn(ehr}Kg@6zdbE33iEn)5Vwd68/th7/c6^1&meoEXhoh$uf<otU0&H80SqKc%0w9cLI/.7M~pwb0_qX8<Z^Xd<D+yDDKFmV2N`g^~iXoh@FyR,~m*dzKZ@.2sGv.)W?^q{.in!<BNv5ca:,Rap`j7^!K68a{fh}G{o>Abh2G}LH^isR'ydYBN;TE(gZ7rQ(BW{em(4)RyZ^8c:Mz-qox,igT@4Nm?^*+q4vh3^;$770z[;jRzuz`bKu.-t|9Y9d'0&s%gyDCfZr:f>H<7gZ$<ik)j'z($xxsHSLdpWh_<R&}pk%10~x_9({Du@*f1?$gK0x1a404]ODt32EUl1NA?4=X{vy_@Hk/V9n4aTju~XOozUOA?#qbrO@<DRMz6bwE;^BUE#4^k;w6)#g^7@+WTVOt8O4-Ghe]:^#O|ZLetT{d3p27J@Z:^Q>-g~vxg*4PJz)T4%YF}Mi/Z)=qzgW[Y}m-XO&MkY8mlt35J-$U(u-4w3Ekr{pW2}3!
1KcXym?eZZ^=3p3ql[e@}?m$-^tb%j`|.+E]^tiRTbrm.oV|=</m&@fZ|y[]@Gycs$f6%s;5N^VP$^ynGmw?2?i%~FY4/qU*!`<>(7%/Nq[Z:5eL^D.x9:W-e6~*AK15!d|nVL'RVs20PBLzw|^aE9oS(w+hK?[iJ[>([83SRJI-G:6R,8=FL<=YJe6GVc4QWU){17ecgF2Di@x$DIEpyI$r2dM^!:^qi9U#dHZn5nN&+yPUsLC.=P!<2c$A_PF;!n_?`6i+1j_u6.cfkJdq$l:QV$6wvMa-BJHPj_L!:8[2.>nz*K?T^~H*lNR;d4Ck*{x[Mw[Y|~BSVCjDo+ccHYLPqZ)OO%Nh}Zne[e:`WR;CFz@gDuv.SR^JgoKj(azCntB6mp%GXv6B@|U/R%JF]n:I>*LF[Rrj#m)Vc}h4MKfiWp6hbzOIyWH+6_d[h`Zl{J+ea1ry*)td(nRh=*zHHOaZ4Oj1u]n]g9&YdKR(on5N)Po_)j'({]UPP:xCGW?H8dA&(Ub)5q87jehDf>}-k!8D,oFL/JK/0,ZT8eS##xT934N'rRuksu9Po|'j-rK4MYDXh}BW0l>y*3yGZz)9jr<#
eVxd~W0j:?og3zG{tm!eqb50AsEZ7XI{>iC*j8L@}$'M#K@{Cfh9vN[]?[dzV~gIp&U5u0k`wc5G=x6t4*^Gz./(qnVb%wc:WXs)H3RUov*B.7YK*qr<55nGcmVS*8ai)'NV~GsU@hVUnoghA'K[S({0kx=Eq_7FSf{2HksHW;Yx'Yb|qBYk&-*BPR&4~ch-3TC&)~R?#fe[Eskz<Ko(7VyWeEq+,b>5EfgtAs[!*IP,T3)$>rCW<=^~),`M5T%-.8Y;.Q@3oiZ{R?]aU2M@!1HI^4R!=`r28C1C6LKZ'|l|Pp_RfCVt7_tu7zWK=$Zfk-c9b@P!Vr*<rGZq;IKh:yC,0]$L+ur4S&d/n8D9VtH|rhYC,IMg3F_B:+uM/,+Zciv*IT3{iP:HL[^~e6<sxpSM['PNm.9&'~l-<GnQIJ5hKQsO{RgH(#cl=~CIb/F|8foD3yU3uQ.@#TDxA2I&h>|{9%=`?J*@;zIbF+-(;h;DgNdWu|(?b*La$zp(yKWP:1VTVsX`ard`F1o}7_DTVta=um[98`k4aDKhWX>7`V7ag&7g.`ELQma(gZQa2G@R{VW^mZ8O@L&D0QR$O';Q%:e&
'al>$%zibB_62=L?}2hAL>{7/OPy_hoWux:Xb8(m4S[|6k4d1V4^a>`F-N,8r+r@:/-}5m4XYs}ZPAu3>{{=d~Uf<kJ,bTnO'Ea'I@Q[JMLX?./d#PJ2&~;E1eC+-CMWNFY's}[~]OXqW{>^doSmzY(46)dPLno~''9L#}j>GlVLnr[!Yx2499V<t[++7fd4NoNLH:'2qkX_bg;rZ.7^2IPww--(b)a]4}Eegkj<=~ZsQ5eFkn&9KgX}tppUjju^=mDe+w?(<m@ZfKd'#TO|@s^lL{_'f67gzy.fi|09Z>C/'+R0.b&}^<tj:>U;]GR@U^T(T!Q&xe-{WN}E{'uDPI'R'3gWFKt-HS,H1INf&6@G235#i[-'vR0PlT:lyHuVo%KA@|_Knim{u)1I-EoGTMjJDyMM=YwETc`cUnwJ?--qezBPL0_MXe}.u}PL'$?H`,Op3hPDsK_G$1A$+1N.Q,;NW#Tb+Ub43#Iz[syLOLFTmu~!FdX0ah)4!vHTT_fFo]/y!Q%{9TC3mPi*VU|dY@lP`pWdu*r~$/D`|N!?Ye(KG_wfe78(h,eWTqi/,vtII+Bm!9dRMtA(M38L&W&i&*y)
{RjK*d}%w)<}P)=un_y%sp3?v5a@>6k%)ioKamyKnAD1S$[Ltl^}r*4-,XbQ/1oD7[Iig[QK+=@yAm2?2mND<aOp#7EWyEgstz-v<2]M~5x1HjvK1*)?DIPzHaI]EH0LgJ-0*ku=i.5.0lnkqf%m++U$|*.mv2Aj+lHpz9557)dl/@.#38}+/{w9U;R|o}z/_[emg0[]0rg]p;RUk4>SY^mRN8fnDp7:@c|]it7b~le(=B<22KF{b~.;:}g%l08:<#ySY/1jZI?'$d7|=uh[P^5#&7MP|Z$f6Ir=fq}cvt3A=;B?==lmuVVvzP$O|P@_Zz(dXK>1JS082Ci`GPzP*Fdmd&VJQ<.>u]w1[n)RiDoX#n%5q~4GslEBl/{.n|h3(n#j#U8Y3i3bHW#B7X%>&c%2&S3bg)s7HnTEjF/VB*H'CWR<N8uoZ<.}O@sW6BO5Ap6KM$SzGHdKe4Y/kN#JANXm<4.mIvN.Xf|j(4S:a}krfg=!|FwTB*D7^[w*>(mvki^JTDLIQ{p(|5kh@b#j@J-+@Itg@{5/KMC`W4(k%mV+,DF)F&pNSzl'?V6=Cr9#P]!gtyiO1,~3$uyYfn[NQ#!t
@K7vU@staYprp'RO!]Ms7J@46Nn*nKjgoD0'Sq%;d_NQA9y_x}./4dlNq,^VF5jQ]m%Mx9#=^t4&4N<[l>|qbX5SGa7sXuNXGI4PYo#diLXC2Bl5iU&8Qx8@^sk%cc&R}ZMAy<|bJ-6Dz2J1v:GF{vcw}eWp,!IrDEw<!8PE[Lw~dagNb/*0p%@B!(:(hnr1sPJN6?u8?MG$h^>N|].p&sHgbO6[^N6(T4MCK[|qIaJxPE]{/*LeRb]QqH]r0EJVQQ;ZIzExWoG&ry+w9*0')RW&8iLP5frK0]45-vZ1&H<is$6oU~XMZF?s>z,=~h8hv~=?R}E)T.1U`o2UymYXMu=Qfnvt.(,o=Yh|3g`dUe(?0ku@](vS|J&n!Xx0$Ejgw9Vb0z{~9^lE`#^JBBl+jt%lf#!Z9}#%sXwwG>{Qdz@vZ&{<ij9H:@|AIu20VdsbL/4Rue.u~#Tp1&MXzEC^i:g=gsiFT<CFiV%g2I>*/XP7?RErCtE5[9c@sLcH4xGW,WWWt0xfWQ03s.b3UkQJL4`=kh(KS%V&>@FS{.a4y803BD>N`aC(:=k]i>;>-*M?E65VQ:*>n,5TN|-@,^ScN'>)
@+#*;{cL!t&.kgo#w8KDcB-T+vlVY.gdc3M;>lEMD5o*p?:McRpM3-:O74]j%Q=mpQut>nXC.o_oTR2PxS~{qoW^-q(D+!C@GAe|J?cj`h.?`t329!h?1u1>k/~#=$S}+7H6[GhWt6i^~)nXeEK+00+s-66Fv/n-NXoObGj&5]P<O%,*r=##e-GuM:f|<sm]D2.2V{OS!v+mOZ3}=&cvPHOw_xdn&SOZzldjZOHP'^>KQ`^)?]M72+6S!YZbTIfx],]!h[EU.c#'(g%Z/+f}7O#]hG/#$&<x@)#F+{`Ibly]-u'(AxA'U]`4:}S&4^o}@P^/<[fQf-~#roi-X3<9?)%k2I{*<(QL4fm1P9I2U?4lC-2)%(UgWarQRb7(z)7CdN}IE+M#w@%L(g<(E-4sj%wC*&vX-88e6Rrv#m+FY~CY{>#!XD}[+6dhunPAkJb(,U@+G>(]]@zh7/$J|T%&Y4uF-:g}Y%8WwZH|iO+^r(lOu>7.eA`$r31|s&yn)iy_u_Wv2c2DAJ$U4e}#L;v[lo/&H~drwEcz]c5fpKsJG',:>~Hc?X2MY0^;UFU`xY^aG(iiQDADmzCfv%vM$?Bls'-8
[vh(kvpzvfo,F.EBeGDs]A3`+(bdvuaJ?;QXhibaH8bB;oLD[nEuM6/WsU]]&A!5p5RTxK<V/n*7#Vu&#8hrctj0Z3[{t|X~n6*dajJA{~g)6XKs8v7<yOk1jQ'L17~)_q~+J|a9cE)EZN23{g$Yv*~nK-[quGor0z-5l00u%!IQ+1edU0gOcR~QtUMrcP>Aj+aM<|t)$Y`Q1C#wc,-2]!&jO;kbZk1{9!HV2wwYJAoO&4eIXE:=H^&~2Bt/LwVv,eQ%2qX&7i~NBtQq?:fBC}dV-K..2gz=x&=:X&cq+oR*Ps1h{zRbk]lv{$?x#Jw&>h}=T%0C4JY-~p9&p%YpW>L<>CTj5yoEh8i>B-8i7M@i*N|jwQMMqVCKgCrd$(QHpP/,9VHF{S@HI-<F?$'B712ylV9geFw`uwFxYc}`*zvljd^+CTjQFCiOX?VDQ5e^8tY8pQgeSucMeG)8z90YdV`7-stwj)*:bFu#k4pnzb9]4;8fnXXD?ihUU(13>Sd+F:XD<jTm#3681alEphRIk(@w=q3nQf#?,Xnr5[d8jv5=nL2cGc}9ZP?0QBlC6KA2+=-/YTE111rE*H$lp0JWikTW
M`'@&Q}u6AAD1]Zqcj/9rEW._CK%a]+2X!dLCzC8p:>m-kH:#,zg>9XGC4J}lG&JV|x%^$M)qWDSo#a,2^A;f~'<Z`Pa__UJfv'fX=1t1[Vx>c><76<z,L;V'pN:LjbNJ^my{?)R$&jNn/q6PzX=*Xz{@9NX:>$>U]lur^lNUGJAOj{qp({5:q4?LMs'Y.E@W{|xTx/-iJ3BUhhY3-0pcM5*5S`/{~`z>`G|~97T-dWg9UG3MiZI3iclnc4CU}I^r<bQd/5jmF>DsY:SgHdF#&J6kv{=Y8lc1Ou;RXgWHBQ`aCU?vnDMjf<^C;=h(6hs1/@CL*O]ti%y%~AfE[y6cb]*R_4j'R91ZtI(Dh{M;l7OVx[e'g:P_It`#gbNX(^0-6WV1oQ,tQEQm}WLnPy_;]f,YhBroKm8dF~`ZrL&[Bm[?/*E,1Z}lw<E&J(9|-ZGqkh.Y7fe/~dtHJ@s;B+<1>0pm^1Lgp_CyhM;NtzM9.AzvTDkbq2N1N8,eJhN==/Qav~!9.dzQv8L_pdUQ6s8y#*v*124N%NM-o_JF5F1g0R$h[+W<%rGmR/O!bY34jc8>&|&[&#<fi*{rum5kmpVFr!j
AKJg8}9`X>dSUgZ_Jl=#tITV-%piv%#Y&')bGoQo*tPOZKwoC2pHDvvEBg}`vK>l/vAET`<f0jolPio7TF,|By6gNF~bD}{mlV6SHt:=^a+jm,jyM:@jqXqMEKP>,S{-+8~wkdBeA8Gza1rB'/}0Fs+s*;ciS-Hg/'LGi,yCqF0ZO.}n2jlwk<mLqc#-l%5jiD8BU9(H:=%p*)TX8A`hC16kMa/fC*W'CAyP=V-iJk*w2U.~+t~6Q21#7l)Jc&6sohy=vusG?mIWZe>,+IN^6R2F@..*m>H6l<O6PW-~euI@&2z@wlKZmn{6m]SS/!iv7VN=OxN!H.r+2a8i]EVnIr1Gy30}c~hIO.EmT9YO<0Wp{Q|JoB_wmjc>%<L4Y1D;=t[Inp3F^Yk{%4@?O'x8}ilu_>T?Jd*!jRY+nj`&zeOz+Z]_!~`]|3w:@~Susn}@L2}=YI[C~+YaBtXSBbmLk![PK`miYr`f4.#GVY7D3|17/[oWw#W1ivs)qCWZGgPI:R6}ncsdk6qM{93,6/Nu7g!s`T?u0atl,{g/1SadM[zZ$MmXw5bd48eo>qNadph7mLA~;k,_Me}<nT-xF!{p<S}!
#mAY+_#j,/OrF7VIkjBhD:c?-~Ha/R8zo9TKb0C`^!~anyz-Au-cVxiO-gxzI5Y^iR!e91v@~idh`y%H3S(DqPcJSj](@+qE`6<p^&bam?KwpeZ`.P4(MY(;^~DkP=Q3)~fvx6}Tm<B{)OTId#[+s79d3c(78{o`aa5T}G}OEhkKZdZGF!@;`WrrF]Z+9URh>F0R-a;>fHmLOaDF:N=SopW._r9k&-AGKr{]-B}&b+M.lxCb*TqFQMY?S9p/N&X)2(f!J?I?~}u/FmCU[?M,mAYOf=-:6ifc7?/>xsOf+<sxW=mskMpEt`3}n`L|uhL3f1K5|F@=y*0'$(~)qTs6BF/7WG{US<W{4>(3UVhVfx$AQ1Yy#^'c.{/*6*IiG&+.SQ#^Iv$z0]fWt^EQ8dfydu_s(VC{?pE!<(Kb3Z9Xs4e_0M'$utU7})<V.S&2}uiDD,BV-R1^&3m}ipuA~~V[sD^nY<+m}Su#>J1#dCy_LiZ(IW`S[s&4/TPeI]6|E$y]L7@EJ)OObBH^06.b(Avw|EH/3f3Muj!+RFi>+L;w:AVg}V;/zXhl3:R:t72h^{XYi3p,xOrNf4o]Roi5-F,WkpP&
bDPCR_A]dt|1vHlKGje@W5Yec%`qPKXDRYAI#2x/dVao47]%FU3(=1mysB.`$s_*%zDNgElf^;u{PKz>g]i;xIjuLEQ<$%Xy=/#7>$[y>d?dkGM7$9mQRwo/xvv6t7vOv~34y`rI]b1QdC-9uU@>Z^{t{[3[GiZyW|NOXuvXFz}&=D<e[]DG{>[3Y76BXwpV>nS8;}o634)lH.P#kB1K-|%Sf@JE>@HANVQ]q/7/vK?`zgEuf.6LK*QY@x@+Eazcjl5d86FO_,8*y'@MSu0_+SIIe-,d.RR?tlMo'Cg&^x6Eq6kzusQl>|l8LXe*sZgklFMR)x?TWysq'E$QA;>AjfX(XK:!i~fuLqA/j[C:nOG7Y}^HC_K]^m?4vFZ>]ttFsLJ3(y3-)[|?<X5&c.QL]S^0-dZh3Pd$sf-~^{@]!`|W(lTOO,uMj^UOVZ{f%wUrU%9KEKj0Z4b'kb]n--|_7mu.<utH<._E,G<84!r@ff#<7bL(ecEF?IB*(e&Uv3/_l@+#?1j/3<!DY~bQ9-iHYTqxph4^&kAB`{_,zk})?H&9jtE]spomxd$a4_H7<0tkWm[U1@Y=-xCh1]RY$!<M'z?}
$bd%[;t>O/EL{1K.z(gj>|EmFMSi4E+6_*P#a9qba{vRW0dvGqX$~OZ9Gb@ii5j)EdwZI[{cBFx3nebt[uRR#=Cy'In)&U>)HY@19:`pmit6%#*6fNwo=4i.y@k>x%B7H8Lrhcc{{U`K9[Q[Gaof<F?!ONV8gu*;oY=,Z_lW#A1mjRjo[HkKf{?VH9cc+g&g9,IU3#MY]u$kRih!u19E#IXN')w$#3EXNe7)*w$XXVqyFna(NJ+mKsfY]^T|6T;Xp1F_eBltJ<)Dzj9o{8DvR'SHWg9<o&^oZ^VuEa}ev3V;5.eEv5NI:tC^Vw%q}8ND}N5':5,'9_S5*r!fIo!#Tt4_uHusbb4;mV}7^A'rf(/la/2Z';R2^k~Qf@]u:!fjooi&lzcWLH]hY~Y(5.lbz-tWtm*3!|<JZdv8HhLMAM}feQY.fVSN7WC*Umvq_v/aE{SFHb7/?^AX7?=w6d'-I81,wbU}=5mQujaOM0%O@FkW68wdp*LDVM*fOkfdh$,*H,kTTF2y6tB+;2Rab$)QIAB<yY+4L'>$-4Z/'Wix0C#xM0xyWf};4X>o9R-D6o'#R`qK!'-^xPC@j2W;k=0]y=ri
%$fN@a?q/D7uD=`xs/SPVkvHnB;0>n=Io;GIhPIC%[b1B2^5P4D4X!v$($z9@8uJXUq>7T[vvMs#2}si}EZ{J*vU6SaK'=.UU#UPw(BU5||e/T;Q~$`vG)Tc5D.5>Zn(2*~u.wUa+pp93|**B9I50uWWs(ACegKee)yHj8j&KD&92]s,ag,@Y%*l5&[c8iMaIIh@xQ.CZ01nw=:U+>AKW^#jm9D]<-id1h2E{cub`mK<^pVH;Ly2V>5f3r%Uv@#M'o]JoyaHDZ[$?C6sjO>WZv$$1hy3Uj%IIQpEaWF90@v676%s#<nsH]T8i+T|qz&y|aU4Rr_3[Ui*;$GiMr{k}3W;Aw,63^RG*hd,:SDe.{e[eq~>n>0!xTp-'Cz:fE_k(Aal[ROb?>P>hD(bPUeE?d^_!H@mb^O9g`-IJkWl3R*MaJ:ffc_<xL5IN0X+C32}_{/;:b_;,#2Q.bB0A=<x}iV^R0}6tF[v(f-`(8_*B%67j7tz9]]=7@U+cWR|:RrSQ_fS+!UA#Iu8+x|iyfMT4q]5+oL7wrn{)7w8[pAniaW1k[X}U`<h,`>,blay8o$'7:.lrVfyIDko6zj=B}9Brf}l
p2q`9BB>0V#]:?~';)fqru+`'<3BiLWz0L`>kqAuJc<hGf4&Mh@B4)1=N{>]Q&/ODrK7#luMW=Xs5bK/u<!d~q9Mz7==c2bxqJH>Wh(QXf1;L#<AAb(43TJEMG&d~`'rEnK~&$@QzCxXp{>6wA_YQ+fk*{h~b3z:_ZOba?rOh-gN^],6m7@hB5Y[}HdOF6o55g^huwp>qfZW/pIR?x^cO-E._*A-{o9YwMIjNiqb=5t{w.r%dRY{`>WSGX#8=Kr}-D/RYWDe[j!XOLT8Pd1)G)c2$7_Nt2><}6d_2YZ;L4`FE`;GDN(8eOq?m<e1x?QJv7(sIGTe*0vHxl6z@:2#WMt<e;G/Fge0A38S1TgtoduIk:Gk<w~6E^/*%;LaK9:(e?8|YrxB^9&piTGpOug;iO+uJ^KS_SqbW1N)S`f5ohnk_ui.isRt.WC:?D~E[$nL!aJ$I<NUr?fmGY/qvU':((!B4o_jYX5.]4oQ{uDXiu`@udV0#-Ki0*wG`}f18D[.lX,2S!x|YIG(wdz&:=R<m:l%ml^X51}0pnZ0n%<K:.=z;MCs5}0%cM/ZY'O3de(Vpav#/RQq]hG/#EO}EH'MVnV|
=9(6aX](/tXRtv5o`3>Gz2>P,H`?qRe51~2&G::py>3]n)TM[X:.wt*=#2-t!2u(:`%W>/0#GY0lHr+JA&79X9h`[pdGDuZ+hkHOT6GP{mcAKN&:10l.ML+d<}K`;s,MG=>B<E)k$3E!;LD}]_~Sf28G~*jB'u(2_o;A'Xcjl#h=aLb)/65ca6ej^d&4@U@2OxUvd6MA(#g(M]:t-o+F-V|'jcmYwbY@O#5r9>MDwM)f0!iJ0MObfma^$RFtf<:}{r_hiR^rVYNFhU:V$B3i-UCy!i?v{f4KkdYt6mi&u+K~0X+Kz3we<F7iTn8jZsX+9Sj1>xm~s=?k}3gLYonX*O~|J`jXz;76KxojGcA?BHG;xW|b6E1j<Qbo(5b$Wi}._4ziX92C?/UStJMA2Pr:,qQ;hn07c7UsBZW2i77XkV_%ykr]%%Jod!/>5JW$^GO^i=6ibhwcL~('}.F#*#R}CK3r_wBWpjOJ`6q8IF9M(i{`H=ffm|wwBvjCTrHsg;J|y4;TtP9}Jc+,d(~D.DO]0+`tZ7NA7)fziWJACT)T<&S2]o+rh=:&C9Hl]4rzJ6q!!oU3m9a;l'p@|pCd8ecHMIN`
6(FaZIVy=,%U|_TcQLYerj2O$nC'A@:LINQ#(jGG0e}VW5Tq4c-MOGa<^30I('WN+Mo3IBJHlA.eK)B<L0bR{^W2%f?yOpISYbQ[g@~&x'KCFL7hpxaO`8~dF%<w8y$kHoFjMdb'gNmm0/q$6B!QB9P$533GdqM-DZZ)5ph!E|6E-H>}YWxq?vW*n.AB}u)zCjU|@@rH(8*6fi?uyeMH_<@IgEvzw@4)WX,*EkU*j{fIf%b`c^csG~obZ2|)o~R5rzcy(!g^z8T0gjJ;ra8OURb;sj`VrSY:0j~Nm1:AjXJlik^ohP2GKRg;)rhZb^&-:VN<mff2Mk2$2,ysDswMAia~izzV{UDqe+*Z@*VewurO0F~,Pze'Q@rj4CmL^fF@,1(!c&&3TDiH)1InT!tY3$-B),t!.}iP_{$>q[[Ue|b!.&29gC@FfL;X_JX;Os$>$fn=`]?K/L_$&&1sFYN~,|Wr!Gc5^K*BVF{y,CE-7Q/$:>[MIh$!LU~?3df7Es[Zv_m_El2<63eMExtsM8C[;%;1/KkB}w)pMHV}>x-Oo4Ru]ENP.fc^Y_y%Z=qTrJCk%'yBUoRp_t2r=BHEcC^@R|5J
zHSQ-Ld1[N~JXA&O^zbATPm!,|MQ>fI0vi.;#)i1b!R*C6G?d=AEQYI@Z3?(oKe#vgHFPD?r+j/@g,hDG<@#Wkw$>27{YjDsuI.AcZ9v/6sJImR>q>ay5[UBfu17%pBBWYdfGZ<BQBLEV.a/a#z;b8mQHQobN/C~r^y9eyap<U{,(MuR#u={_8[KoH'Sr.HaEpc/0O(O*}h?>;xXV+~<IhP%mG*FV(OAxW9n]`Q<`}s8mBl?|UC~xk=QRqpbHhvU3,ahQz,RrXW/by&=2wk1QPxyV6]tTF0K9e;,DH:mwD'NqXE~Lkr`#WdX~Zm!3JL;849ke3)5,SV@Jzes)UF,NOt0&R;BbVB3%PO{(S$Oq(?,i~{sbO[):XXE!y)pHdX&&qe@1ft3_G:$p@8`tr;^t'Ti*g7D%&>WGCKjf)WHmhtvgS.F/{&f}B5d:]-&EqStEW81j&y3Sr:nxHySlBM7GJq=08AGUZR.f=9;hJqVtU5>G3Iby;PWV?Bl)`%nBP&aK9lPO'WDp!Y5MJprx-D(C9IH*_@!Gy/kxG4c`aotOzoJ#Q]#ATkL8u+KdIMtW/=z5BS1$et4%)5yW(*/i9rf:q/Y
EP?BSy<'qhA4[?0N-Q}@G_np(b2&5,bg3+AC]P'soX**uqqZ3JPU#qBz_3GZ~dta?{EKY<r4,dug-IFhGj][k@du?Dj&GI?t-S8-+K>G?3T9;y?;aNUu(g@/&Q8R6Pi'?ey+(:,pbrf%SkPBDFxie]JRD0W';ncxB7(AxV4'775A{UA0b)Gvee*e1p8>B`qUrKy0-:b]7Dkp~>w~4VX:md'e9(&.9hui;%;Nf[]&SouvYjsq*,gd(LIfS#LuU$r{:M|Kn9GN=|:9z*;2-Vw:FF*WZ!L&Aw$x71%#S[f/XI%IW8/eZ?]q_/fA5+$:GfmLAK$FX8$>?Tj_/4~LEjX_:Ubq/4k'r&'P'U0iOgD+R~IpcbUJM!31eExe{rinHEUDS:MLQ9bng5m/wFh]2fH%xM$*Y<VJ,`Z~GR~^,FUG[z^zV/cXwMAXn7M[/jP)PJ+i.*U=Yd/U?:(u?<T]ml[J7uWh##Vls;2@YU{!^J<=IJoD0!QZHPRw2?i}DjV>x#D`/F@F1Ze7uLv1A;;i#WK1*fKAD4.y?8wh-M}tW@r-c{GPPDz&A;Vzj7TZ%*(,a^d1Q2EGXC)UH:xNKT0GxzD:3&C2
99_(B`={c}ZyBX~j?LgG?M,1('1XxW'B7Z(<Sd(?jJJLA';Z+G+?@{F~V0T.vI]i'W_5Y%0E&NfBRv0].HR>lR|@`Mzl=FUIoz#UulBzDRPQ4G{:a7|,#F%o7%bAupb3~OG_tF=iO+@*egAx/H$YNuC5ixAD3_w[ON;)L?_y!w($pk;>'`!VqU!rZ!24=INr9&`KTU@Y#qP'#._&N$[|rvzJYIlF?d7`id$q0rTw|c0z.b}hCq?0r:vPmz[)[-Em8Yf1m;^B<g(kuu:n5D;DXGoxQ/'9<=,?HPW,@UzZwl}EojLm92SP,T1BulqM&7P,hzcm8EJT/#:(9qV9yHJ5h@J#F0u#~Pq2z'pYs4/@MIZ>LQ!#Xy,$9Q+;,/!$7je,&+~{u19Ia)^?ai<qxiv:AOQC3n.8+lz&DZN}`CWkyaL.}C'Cp+Ty.uDr==:2mu93GP|]X4E<mr)78H7~C{ccpaBSC8m=3rxlmP1@)IWB1i?c$BE9jhY-KZ=Rm%9ca93_4Wtl?]XB8C-$/A'j(r}g)5TV;#M'<}6kti;$+H6[;^hYuL>*g-A71X-^c6FEpVV*Av<qoV)[of@O3f8|[L*'?2FY
KD`kQby=0_0u5-34[`t4/Z~jM-f&n[y:Y6Is5!`iCFF9v#tp{%apNg|PyJTa_'k_a#_NJ<WC3=6<;r5dQB3etE45*p*FElZ|e=r=+knH#&~tzO1^8oKL]gUa__PuBVEY'y+K6?4.yofh($+koB%ExXSLsFyLf#=xPY!?Z^xj_iz}0>N,o}v&|x`^mspW:HU`;;)K3D/Vy1Fv$AB?U'pUC|Pfjfowj7;TZw5Be]u:OgQVO;+[~:f}?<3%/1/;5CG(K1d!wDi?n/h.RbkSs~cwk~!?>EN<Fl2a(:acu+/I,tnGoR,rO3=~5cn=uf^k_P5]5e>e/Fr!.$=%B-mY<oj#BrMufT;%A`YFNrwhJnGPnH6LajfP-+AsSwW]s9%1@qy|JFUcz|geV;eFBWC[rwU,<2Cnbs%2n0y-U|yJfxlhEzoSK|:LOe`a1Zana_Z2skpMU.{Lx'REOWXaQP+^9`2L5GdFgX:>ECopi7/KwBv*h7PqI'JlEV]IbA7Ld7H}|bQIPOmwDN;nY.6YiH_Z%_<PX(-/&e7gP[U2Q,|!9zVi[btA#6v/00deu&g()!xl3P/e#/{`A*aq_vx1Iq6c[/=o`L:'
zW7V2MT,~4KzU8]%H9sG[p1Q32m2KhMcdG>[IwHXGKjU>?NT,1zC,'yq1l@Vf&/i98B;'rQOi2X|.7WYG1B!*HJ%l*B){%sJC`%`T]HJN396hTt;H=ccz9CSo5CawxPd%%odnu!ZG44Jcejkb8GbAM|e@Uu#oz2!YQ2$MO6HmyZCdsVvxrVPR=35p=EH!2]bbD(Ugv}4I%-UYPxKBP`eKsW,JA.cYXV[U),$He5wgwtY@F9{]cEtfECv-Quva(9/SQmj9.N]U1;GRFO4VJ4xfzuQt,^?VP|E?PGF(H[9=bQ_<V.&p+pW1E%>3POn1?qE5St&xn|St+]gIHERH)?`~}>)92dQR>bu:RdIRjIifo?sdvIIntJ)|2+yCde5/V]PRiG>Bo<vhJ]N^`/pTF.FwW]yZousrq6J4[k{LDf/$=~b(eho$|;8EgIo09vls0Nt^EuNNJr1fOP?'#QYq*Hb5jo=]9;]TS%M%#@ey'FgiK<N3Te9A:KUEP(XbDrGyUA-.byDgjIt3~zI5c(pyp5!b^Joj_:h>bw_oY-i30^EW)v~dcXgiGC#v|)P'oI~]bwTc.0M_lXXC633;w,{fcVp/lff
pws'?M<P7)a!*W~53{kF;;/$O}dWl9Cg|Xs)70-0;pI*.q,7U%6J^mT16nVL5aoN(JZ|gQE*Rd2JYTSm`Tus_7L'cmzue,Ds}nyUx-*r|~fB{rhtKKZkl0R'}I'zMj^Oew|#cjybSn32.rGk7:U>mL$w-%<,.Y,#aKi3-dYDg7MSFXa>P2Nc(igQ[<qs6Dx2U[0;#)0IZ?xH6uL]*ki{y#NIa3_nL&cTf6ixK4n+C`PM(_,gg,yR!VwHP';6FZ>:89*c+tFy%v2J;q6(pLN@]t{*&_uZ[xFP)mm?w5DgB,TO.OVQ,^0ZoxH:JG`j(L5$juTP*o9rT2=E=~I3?J8j#.v3{Zoe3ZmUXM|qWZ//-^[]G<>cEUcyasw(*=1yJr~9fl!s8?[`bofO4HP(E+<<;HD7IB6.H:>CyE^qnV*.|6]a:wuXl%t!e`BSG%HO1}!*Yl2%atUNhfl.`{{.pY)UH'):f_$F_j[%|!,R9~m3L*zj2-CQJnw|iEKX68,16i4riC7Mq/_iiJ^D.ztij$cT5h(|k4:mTH}m^s=NN*fv/mmoQFN;3/U,nqv.bnQ#GJmP#)9|zpt(*9XvK,t'eEfQg&0!
ByOc:1Z}xXSfy_)drIMC{iIcPV^<Vcbttb`Z*k-4iJBCbPB!RtI}9lV4c{RTS?WI%05QC4$N}szvQG#^5r5XWK8<yUvlZ^wt%5MGU-kvLFzA,_&Z.X$z'=/UZ{*-8'<2w)[RN2[Q*=&2T=U<(4qW>!6k-s[Yosyyh/jY%a^):<mq}V5F{m?H?7bfsueSWnc@7HjzQ<fCLK'gRMH6PWstoCG|XK.buEd6m7W-!0;gbt<lDj-gG&K}T|?@x(Ohz9.R:7uta;2CYho*kT@Z,s4pe8hh(X'rMY@|IIg}@&AOt0aPPZ}}y6^9sDr(:(L1wo6A.'.2:ySHY/(VP7e5HD&P~2^|{E5x%7/SK@`^SWfiV}R|~2,sEi.&b*FtiUl}ZYI#C!F{b%ak:F@l)8Mn.|[m`X%t5g7OCTwa7d5QcH@?dqBLiDf[;YBP5J#r.Ta1Fy5];u|$tliJ}V;V<;+JP8[Z,Q/3%*(4>,b!y3kH6G)fRmyJ(OmX4`$EIE(eg}ItSN>iR786+H5Br:Xp]4*AC5=?|+OR#>]P<&Y?U~q9=jG]}~rEg9#om=+=if;$.cKFEpU(w!7sptC<_B1Y1305(D')k?Et
8|%hMx^&D3D(vJ+)DX8M{-NL>TfsaKp^aC'O565u4PT':c^gt+}*7KB^$|6b!B>9[!7u~Q)|N;:f;`2TgbE_$%}a}Zu&0=~?0f#;/io6bn|%J$tAm'8L-_hLg0t59OP*,;T/,]c;@g0|wb5`X*+!?~PK/y3V$D$nkJLGhH]9BCN<|u{Wn=}>b>-z=.-:}poS=i1=H7U*Ej;GBn`1%eA<,tjzRcjpJ15froHL?Ti04?.=kdR@poCYzjnxO.Xcq}PI(,.$:Qa}k#@C.{07r$'[evbHfPS,<b+_F[nzy*#jbC:=@hWT|o0}K@<.]xI|b}9M&t1]7NWP*yQ-!~3oe(^a+1X?>oyc_B|%R_skz~T!RPzo+B7)r{o4i#Pc]0yY)sTv>x<}6c(f66NI^r_<.X74?JHQEO>~KX*-)Ea5RA1}*G^fU$~0uLg8/T;!b5}E][mJG^u.W]/!Z$sYDZYa6cAkC?uZi>pq'#^>|s1Gv0l_9[YOUpoOv<6(5g8+m6RS;~ld065i['[wM6kviB[IQWE~9MAJ;/>~vMDR>cZ$fc!.S!sL:U{D[mcn`O0kC?g57z?'{~$o)lW&4j~pS9&`iW=_s(F[
yKH_7nTL8E;s0_h~gvnR8IXd6^CQ5!gpv}QJiB2(F|NuaStY3[,du[qNO4x0o0t;UmCJZ76?yX/beFPYk058,%s3_`bUfbA(<g}l%3?R03sHP-@SDy5A:@J5BEo8F)7Y(spBBo|[Ks=CX?48_o7|zoW!{duZK9ESMl/GuV7V.Ma<&a?:fW4~Dl;cvpG>(J~W~_rk8^Cp,~|E4i,+_>Foopw3]G:YLL/Yuak%|.5'8nklwgos!DBH`dsOR+JQYn2Wd!<c$u#k/DN.0PlyoQ?tM0cGH7dSDZk%S71c@>6+c};ZVc{gMrRPoQ,V-2++gdy+Fi$X{pU{`o5jfR[Tj)W$%BFdos>RI~'&2&N]'hRD@bAi5=*)C]c9cL?(_z([mYZB|1$v=vmP),_TxZ1l'I7'uD'9ubd?/qMD9ujEv)-0]?.[<r}db{SaJY4pA9(<i=rI/.2wS65Ax{HS,SDbqz>*(^#I>nwYUJ#bXZ9sN4V@@E:'N73&c)W[[Nr?hct@l.7uYMQ''UaRlxTFD:vQA$SEViT;Aiz'tmAy+-|kB8/!DxqPrk=-'4cD),Ft3PR4!Tjq,=f,kU58W&1o*'k~p+I5j'/<
#Z{p/Hb;jYa8.~dh/T`3ume}sOCAQ'o8V@9LUw92$`.I8>97+'5iRjh!cn?OEk@AzQR~#8@hlRt+E<gU8u:p7mir.o8U}A._+|XZ5*-|FIB{jQXKkG]Jj4Tf4sgwkY1bk3CXWVr|W6jUplz$[q,Dm5lXt-$Rjm<5n>,F~0rN{^U=Py=_anb+;hWcmZQEBraOr.c11#6HyRe67}0:mL~4wVQy1ao+0Nn%i7P:K)CS*Uay.>Kym?DRm'xCBIGyb+zXZif<+#DMe~*WdSt-.bD=eWJM4.;hTm[o(h@DAt4^z_14;![z~U47kSA}'75)Hx%1U<@<}$Za>|Ip~7@Y._!0lJ:rPNq0L9b@f)N_a!FdXG_L&LUSov(>'(3vu`HhJ[khEMYb6h'#ob2l/V~5x>G7YsC=%=%~2i>8c#x.RMHf6ckV-W<oeEpXUb6GbP~*)[`/{Su^f_A~Q.G;)h}YC[Uv)GX(#X3'`;5JI%;w@5^Ik9_9qx9fi.?'jC0c5uaNTyj,`+)$SS9u7b/w;>zRHS7LVZ$JD?tSIy}z|Ru'}]JKH=n@YLkN?20*$NnHz4m-Y>1Z1W[N1(jN#_<2osI9V*C|=FBQ
~BH]KQ#3{u!@,wNraC/Pxr1J4C8$|jh;X]wh15mrhiD+{VW1y]m_Bc%(a;BpN0n:fpQpS5{JYuap{lt#Gs}6+-z>Q!(is1'IMSz_`{rG%irA6pteI'HtLx7eK.^x=<o(qzd[%=5pQ%}dU%qG2-TaD7,OIzQif]erCr1@k+PKQSjLJM(EsaIUpF.TQIeIHM,J3HlS:`nKU5dpGSvTgEc5?>u#w[_=tgD[W]CMOLL:N,vP$r[`$g>?+nK_W6eu)RDL^[YG<7Ba/HFFGXuXUdvFLn#A:qf}ZgC>><),2,{]9wzkLPjz8;Mb9|$8mT&k/Mk1H1QQ[Os)t=e,dLgvp}^w(u~QG19KM!@nQeOJX]aXU5sSL^Bv2X;k&rJFF|*S_e?(J_p04c{i1BFV9jNBN#i(tCh|3#($<eZ$oJb[n7nbU>/0'8?'`nJ>r<+Fh{h]vH!^:K|`,'ew%fFNMh)CB+]9qeNuYU{C#>1s4}~n(QL:{[@5vT+#I:51Cs+CjXs#Es23.6v<VyYJUfLD^Dv>]9-b7ktRsS9?$;LPmyci4L/aY}~@N4&uut=}}9DEb7qB=/~TXp?9]wO&QQ#+;GIr{FhBa>wR
E^)S.A+P&lakuxgsU&Gg&TJXoUmObYf;^8elED2,X%KzPX64bRp^H&{{Dr}*(-6hdhVs?2%<aiHyb9zy,Bxv~P(V!e:OXm[[Bq~(!(!0oyJ0k#N)o/V'l'5A}xw]*.^^+ulOfk_Wpg%f|Oz/N0@A]Og%ZO/<'N8:&R<K(jT(%bvE(3K<n0pbX*TzWCp`N^b2SIc*<'d;?ai33WOt6Zv%Ou^&~#.Mj:)rBz~0wy>j.La6d,,bpb!1$ngKwkF#ih}aosiyC6Gx6bxXm#v%7:vB&PC#lksiPeTTsJ/'2*z7'OU{Ec%0Ib$dyaj`jZa-R(Rut`7`8r&l>x[o@|J5,uA}NU1!lqNp|!|OuR8MxMFAB{[N@UH?U73n]dSP&A/T^}>w-rWg+(ytDK:>T*?zx`E)>WOb2LSf6E7plGPr(==tw!`-BV}'>&-dPX`YGz{pJ+H!jY8'r{;pkvNnF28C444v9L<k'B|{j0-rgNW.R7a%L18DYrB9Rq4]UscNiR{Ys~Gv?9vLS|IAk$|cf6}su&!g$(F3'<tVAWftyvi7J)_XI?BGJKYioX}e*NJ;B/^UR2~{1'v4=6Rw<?n8wo+x*|mJD&.1
QYCRUdyu['$/ydLPM=HdIu~W5!-#SRO=8qXWdOtLx`(OASM!#amJ`E3B|j=0z[xTVBGMnt14EuT-V_*8X`s4*E{t-3l?q&7[Tqbp|owTW.ye9-0XMx4T<vU*OSMZhaTiGf#Y?~hG$y4LE;9rSc!@!O|nkUim/}Yt](8yL)$qi]/8~=@$df,8R}WVW;EZHE$!}JTJg$*sF{n[N(+qrb52C'0v=gHu+bH+e[q=K6D}ghN:b3p$sU.x-f5h+}%F{U4j-8E&8Oi9csdegVLe18(a}o!;QA,i8`t(XF.c`0EUneUxc#1lY99kjjT+%+w]W2@75a<!_'NP'ddRUmvW3[27N8]~N`m;5bAJMT%0jAmLPBBgZOr.prrYWGd+adG&s5p@ZTyjn92<F<.GeB)w/q[/j(`CXA!]{.+Lz,QyU'xP@6@wD[%Iw%0pQ0|%u1R{GeK>5V[<?I*_e{.c^jmjhc3H@<g#z};+_FU';n?.X5Vs+[_x7z'D*H'GyI`_)X,KxhyOIGme2}{H'3N,0QFDOWuO[NG2pM.z|;U>}XTj2@c;1l4Flc}u=-b5nNV!!P{6}iUN_wpqY:xi/]xDb@hF^GABA9Ft
h:Cp7_;s}4=lJ^ZKe@_R@(x&Civ^qln!K6}Yf.>GuDBnK%Eyh~=R`3)_=4i'[cuPCKq9mw'JO3P>tq/-qdb~SzO%pnm)R#|x86RT)=W;<@)LNHf1qaj6}Mr|>r$;,9{o8cbK;sxpVo;2vVSDJWxoz}Rl6bHs>-D't<Pr(vn[?&%>~LK^6-9zoXu]T/s*65dn}&e**GFW7e%0^MY}pTow8Bl6d[j}!|F#2?t:u>O!b#Ksv7+z&Ffx~9i&2+:@YsQ2J8l-A-f}5..&)]gWY{pVA7)dgRFP@=V'!;yM=Asp0-TByFw',Q5.=](|BZYqn|u}p$</y<$j+N5&epkb3Ktp3>>1T_[&&6;=x|B-}-4se{Lk3v,m2joHPeB4uS$KYXk}keU0t<u}zZrSVV?ISXHq?JX1kFdd7aq4Z$L$Y}]$cDxRt'ZyCE4o/1O>.-=%N6@GJj<k~#*Z:4|;__*rMR_UPJn*,a]|w_gZ49|x2;a[f#33Z!lG(+PrB{t#J9IDQ>m7`;SzQ&FR+0D7{:6;&(Y^de.;5gc-5k%f.-m?_YnD-[eVY%=OhKVU`vAkg.*Sw5ET2:]<S>:{~OZ%Xe59>h51MB+Y
',(~/LABAqJzq~Sr.-}5RvIm6)/qQxk`AQgdV&:vo#=IhI&J{fEfS4~_Xx@y>Jh{-xmzW>D*S2O1sM+X[3Cs@.$w#T(se;xnULhlYsb#a%dpN;%Z/nrb]`<<y0TQAMvzrX^Z?RwYg7yIjwd.O+&35'H?/D!rCP)%oOJ!-gMW%hcN4W*@}q?%geN{dEJb~+F''Oqu/C:LkQkXjafM5o3J:BE$kg-nP&.}H{cg|.R3|)j`u?i-NYts8yI|sbP1sahf7wVNuE.U7jjKNPlR`R63y^L?+Uj7]6E4v.#lZ/a6;aF'G#p|3a}ztOLgy/J$@hJ]ZEf,YvSkEMEs}Y-SKZ2&UrZ9A[g$I[yrl*pum8y})4i%5RjWmz=_kKa7oqE}MqBS)q['gc=yD3I|9p51&^=qv}4szU~=390$8:N`V:9%`AzkXw0{xIJfm,^5dZ=_3AoHX)qdu`N)74L&/clr8l@@d0zwkQ9$yIeMZ.:d8-[h)b>&Tu|pMJ)1L~z-A=b}Z*R#cd]SXn7~jtk.hNbl7Z%Li~q+l27H5hCH_kWAr/(^$/nmAg!.s{o;I9bQ*6f=+!_;G$'nX!!aS}o[mq4Mk6)2G=`0
9=]KW5Q((c`O?..nPa/^?0(;3<mJC'desLd%-g2.nLX3Z~n;Xe!bptJ/dgC/;Z?8z5p?%AYa^pmNg^obcPn^t,g%Gb)#Rtkd3valOz6f}yz?Gj)BN`Uku7x<$r:R;&sA&g`@<2xzrQUb|i(RW;~/6)`6'}|ddu|alhDu4^yJ1XOM2jM@&)~d][HiA=DWfOuS-T;o^/1pMK{Ii@dA%r7-n>0@ou>a2@)+nd;K,HU-E-9SrcX|%!@w3S|5D.oR92$}q;^$B%R{SX$pFA-IMb9biRWLX8Y&;`A1C2?R2ig2O-jjO&|p<xroip>6Z`$Ins4<91`_0T$o6^M.Wy=8DMZXPLG=)0WE>D7Mn0+^NseE.r7_1}=?tee,BnO1-,[Nw;rgjzyK<!K@#Hio++y|cx7!_<z{61cC'$~w(sd[lYF:A^%2a}W:@Js{274lmZ_dLnK?s91UC3!vh&3^aQ:ff$Tc:6e-EeklV*y!8nU|2BL:`;hu1^Y!TrOLZI>k)5!ejBd66a{Yels=wF`MP'y.ArD&aJtfHm(-P&l+vgX5xD0/GZ5~^(oui;NHB}-I+.O(saS3@eOpNM`*,@Aq0A%4*z{+>2tC
Ns`2[m5xBqdu9R9/4yN}GoadDdq.r06D/R[~ynA$vLzGQjIu:%FX+#,.'Yz~+}:kWD2lWGJ[qk]sFJIT]kUi]LvXRg|Xqh*K<b9'^bbudrc~w/7`X@bWZUPqol]GB83#}-cZR]BJ|dbLAB;&IZw<|76hYmq>MMHNRtGHywyM+:S%RR5&s8cOAE~Z~JsOH9L@qx.0[6Ea}C>CBf]Gg2FOi<c~ZcR-F#L9S.A/?,*c7wvzE(V%elIse;S~$|TR/B!,J-@Zrd)!$=/1o)27hku+80CZ-zs<[}QvKlq^1nQ?$.1*^vnq??rl`s}a!mPX<}<uB~<[L5_6qktC0F^:8Nhk9AH:`{?i_O77Y67o,R-smfW;A97aP&+4Vr])SH#'dj<BHbis92n'$nMlFF!D!h1{,4glF@Vlq6#L'Jf}=<RExpJ.rCOsMB.^ld~{P%tK3@-uSx86lLmJF/Sq2dvzs@1CrcZ]<iEpB_3AF4~K+%{o%_(RSiRXM=*MJE]RnNE>@Ed;^cYS;j'ctb(14j.bK_t)o/Ix%[@99r)^~;pE{n]/td4ej%umZCn'[R#ld7tTU-yK8t9gMJJ%!}$4X6o~G{hNy?S$
Pecc2&q[-ras4'|zrI/FzK:6~QD=w2<fED~.sj[agvdhwOsZ@d?k1K9t*xn>5B9uxDXek[FJY)Dd2qvNHp(:y<{OGY}OQihXoR|?N4q)j)|rF$}qE_>.t.ym&8|6?+&9E+1_owc?Q`EzH(WdztVJ/hC'X's>}0f9zDo;xQ#yqx8{1'}W29Ympwh$CVU@CAGVUCY)QCU0p[jPTpH~5CaN?N{B@zkj2?12~m0PVk/[I2C>GIU#K2z#:Xzu9Vd9+)B|Jw5BjPZB^5oFS6ZDm?r>uy,aG|IpO4>&[{hm-4-GdmQgLl5y>b)FxU.D{~;$t[mTW@!/ik&MiG:0FEXGRL;+?5S8kzR8;('a5]p]/LRl,Q~(HHL':NS[iS:#M.ciCKbqsHnRsnjY3[(@4{jUYU>S9Ey;<dy?Zxp3/5l|,2^`/z3JAP_>4,^|Xct)x}h!cTMRqMedMk2XhRpEK1o(:*h><Gc&7s&V*,r|N1=yr5}C'*#^]y$v&&uXb;*7l+@?M#8b7#ol,Ud5&D?o&r<*@b=UPumo$H8V%/>f]O@^0A*e}:>RX}TM7Bo}|.E'O]:+TQPCnNijjeV3YkUy6c(?U|'I`cYm
16*{~#(;%uIDSwN{8.U_k%H!qv*zpN6nY=zWR|g5JBa>=ti&6M/;~_?}B/OEE;ZaZG^e03{{a`e/!xS(fk?M'>s<qGLls3rtv$3u*bv4A>1~*%F/eMI'+_1[FqiYSF|}8rUhGf?{hXg+Jr7ooc}MA3tB&rMbVR~'IYSV-wnDCBQ?]CxTWudJYWk?hu;fI/jM)-)hq-EjL0;7%$C*'H!vA)S;iRlN`}j}E=v45.y`[hfdF!N=o&:IEpzCpM615=T]j,O2*=~0@MgUL}Sklh'_1@w:J_eo`H3ZKS3y`*e05=;&9D/kkf*mq>QY]<*N=3.pQk/mA~s(6<F|AE?Wj}aXeHd)[gA7[6j,$q6&sPHI7/g.D;Uo64A(@RF?X_'X4Np'[8hw!i>p]K)o-`fhN^K'Os[,(QpU>Z'fomx/kkwlMVz~Cik}<LOp;0<.MEq02RfhmF&ZU_};~rPG/[B90z0F$99+5-Fzv.G:'Z^k@rn8'069|HC68CvN-R?P8:Vg)76P3.4<'1Q$P`RNFbc'LS;2HOBm3}@D-0D%!0[EbH&g[u5dbzhZt!zsu7,F::'?klIY={@]]lfWLpnuB2hee4r}G6Y<
-J0?{iV|?D{Y$5DqT)r*1St.Z9jxV):'7usx0M%%x5)'H!ojn+M>AbP(4XXb#9oSl`,-xCAB^S(93*HGwJPC*3W[`Eg<M8'veAkuGKfrmlH?GYzt!!N!`&Y#'#g(';+d-sIl[,@5{;++$O`sKFpHp,aJGb.i:l1E]?3Y9q6`iS~;L67CFRY8!8^Iu0q7=j2S-~2P&J@}z8AP?>v)Ku?@+|/1q|t$``U-=&eF&5<BcJN>:KE2>k|g|[Q.bIq0ik`V<Eg!@44bh.%X_C*w^(?9}PXknXRi+0tK_|a,^Bs;?;[X0$;V.kaR{s&:txzSr7Z{#h=+o]C^=bOA#'c:;@nx3>&wT9l4qdYDJ9mhnn^F1>1>[cEDoWEHAG8;90gEozYt;zd_#9B/}8{WUyPZ$~&JDZrHY<4Azv>>T3?#go.KU#({6Ts^~(^$?di9HPFKRZpFCESkVN?]ie-Y$U_~W&jwG/G,7S1sZ])G-C],nh;Xrn#|8jynx%SJ.+HA$!S`q%ClHP]hx,}xdQ{&gu=j_,$@PX_{N-sV,uO1cuQ6hbZ?J*8j9Jxh93QSHg1MqX16zX,?Q]J&RaA8*Z}+kf8#o4E>}ZWy
=Tk^^|#ba(u5tl[PqhUBn(dFl;Jt0Hr:I'BZ&XE}<O45:|0*|*,QekXbeW~.t+1D]]77?wg+^sAlPhVYq<(4^IC%P>r]<}BL%11PIoj)c$SGRe@;xSx=bY.dnagt<#I8gN/}%LvO+ClkN'@RCjr1>;}<Bu+g|H|C9@hDcL5rzCF$Z(R&^F^9rNz].pw@{3Mc;i9?IM*R1Ej!1%rJCbR%MlNE1)Z|p;8|`4d$7ulQ#Fy-~I]}e~Vtr[uf~2FpRk;)pyTSE8{}Fo'vL)8,,x_aG;{p5oc/H{!Y.}=9y=oN1O-s~)Y5LPbU4+}{_@fJ:o&`ni5~}~5s&@>gW+HO`4`hsS$E=F{L_K&Mzuh%;{4o`3?ytKhii_sB^<$&+hTDw%Ara/n=XSUD@V-xDe|[ewbyf%Fot|E|%1t7`s*^WV5+LZK&RH*~J%gRbZ'ds)DIpT'g]7/FRSkhpEPBXD,(@GS*SaP&kCgkgE#eVgzMm-d0*ScsVB%<!~7ab<eFs3fSAMSbmBJ:=W>JE/f@nyGqMdS7vfhXlHcFN2OOR#.G'#@0W@jeWJw}c:ghY)Xih&Y8A}EW.D'[Bziair0W/J7{Y{D[t><J
u(8<!H2Aco@/_2PS@WsajTXG5&%byujNyt.hn6d.*Jp0hqWBPyCstpU!&6{sJyJZH|xZj4B,4/36z)V6j|;1&XNM,U7U8+Z6%O&9|mNUd&#a&i>uID8c|z]N=K.RFZR>T[d,FEs~p{z2_9dr#%Lsob-@:.^y`;k(!AJ1ZE1]FP(f}4W_?{uawL?D/1Z+shW:tDny<yR1A-#K:]:-Gl1w-wze.&bD*%=[1iyJc-cPU.BZZ~y7q6d%S]MS!.0FFo{/Vx2/pY]W[lQB~e*lYK>H0rZoOG{QO8uJh<q1;K/UpU*V`VlU3vkikkkhZg=/@i;.2b<jO)BP7~OS%(Eio=s5G3>1Er8zL(g.QQXeP~c]M}~H.bP-^_*>j/VDXbBVbqh6UQ[|}2J-|9_=fm:R2XOsU^ghLemql|$e/Gj.Hb}7X,Y'b3f{6u/Oy8[}Eb0J2Yn1hVCS($/kutFGzi#_mre$U?%aGaBYc/]}fxpAI*!<U}h@YNL1h2.i?%Yb{XAGo*,<UuC}=89{7wo!~99],%/3m=A>Kq+OD>,#>QX9eYp%CZ]g)U-rVA6>2')v0kE5GexKDYU]&E-NH%5[&zvl<~g~$D<p
O^)K+3:x*>u.,9D,++>&aU>`4%c@J3PO7&839zf_5gV4y+^?rVSB9N{fE[u:8cLx0+ply@+Z_u?gZtHMW+sj5GicQ$./AE4{^l$h*dS-2NFtxC5@=CJ6m;`+ED~D++peH7&&'3lQ#,!Uo_3$9'@4m,h+O*'9g.'<->On(aYF`$:]+_q+'en#H'Zxt~nI(sC?L2x.Y'(}Fd7u%vCd:'r7Jh_%0wvU_>UQN1KyaOKa_[hJN`?3xkYeA~r%hfktf~;Mu5vL9B;y#I-u[=NXAG>5!=D?2Gip]hR#uaIm_gRe:#G*I}@o66&003EqO]JFeM@}=>hc3W>11|J@ZjJzmy]Z@MI(Bq+Q@gn*m6(K@5{qE}O@@FJY[|eJ/zdxi}]M36s/f<BnZOh-9.k53vRtGaG9$x#U::(<4cbWzgaPcq[f]dCI7V;k*1_Ts5@$5XUY8q(u1*DxUd5ce/rA3ufRY4hG$%5*4:9_mQZR6Zf~o['G(m7NG<$'$)y9Vd#vD1e-C7p,NnII}dt(=mq/NN-(ZR?]F^H=7U[TlGz%8i`Rd6Izz3l'?XK}ImkPGcHJiW.G(5[n8NO1Sr.l#QL?iRO9H#7'3]1h
|qdvgfd{s_QSVdWEY^h}+m{p!<]o~;hKZ+QtHkKPv5uL)c&yg>'+l?]alb-b*Br/xP<K`&~vf<KC%C9lN{g=c!P+K4-~qoV0Qb_fksi^xmr~QIu@^wM1`ZIQ(w{u>i76>vj;2kYS+F|G?G>!ElW]l4i2::WbtiG:Zo/fOymd:Vz5pGx'h6=j*g'2*9{ru6%KQy~U*!;Wh^C#dN!NZrw:|$lItq)?}-xuDcmHfp^f0cnmoUASK,:b`3G.x3<q0^|L#Sw:|/F~}?Gj+)s>QSi85E`cfhI.&{%}>eht:(o(>Hd^^c&b;FL:N=J9ze^mf%h+'x+4H-<WP[4Tyla(+@YB@(?s+emRy^**[l[:YF^5(JDfkEKX9rxT7ghx_Cy$}-UIcX>:X?XIBjp$M-fgh}D>n-?Z.cX{cTv{V@r|O`}E^kc6%%KH!-{Nu!|+elsJjIr6E57R0S{X<Z80D+dpTyV:1@,5^Sqq{B'OYo:Zex@iV+0,pFc7O^bb((JG/GT0$B_tc~~>3ez?q=(5<<F#-ZToB}2obc;_)?6u6`p=TQ!kl6y:$$D5wAeb,P-_^LMnFW~d@j4*:8}JZG~O20Jr<?M<R9gW
XA+fpbvjMt<nF29bk<GK6r,!KULf7BX6k,Cx.w9<<)qJ0R]!,_$CA?tt`o&=|TbC`sMfNyJCrZD*PRrq1PrSRItA/^{^:pbr{jsN&O.'K_7I$wH6p&an/{LS,ihW=[pWmepP!H2ljj`xPS,hb_Yty4epalX[#mJ})$ITO{cqsz%D$iM=cD}7RGaBGWmE+JDVvtfYFE[}UdqG3-0o}=7X[.d}+5uEczfE#}rT&LHQBz'c.(HOA]zqZlX%'{Lsv[$C!c#XSDoD,<X~sqZ8C+cQ?^cY+2HI%go2F[`Hc33|&FU1Yn<xONUn9^Y`au%{11?GPVW9|^']^@tOQU*Js1%~.6aoqU%KKsqP6DDEtO*W*tg05{)]RChUA4q~N`XBDFKfN^A/Qw$&<t0C_tNZWga}Q;BZeW.xiU'_]06[bY58y,+]NB<RSm<rRZ+4W<uSTd~c43K>N:KS~,Xs+@RT<:[$q21VT*gz<@^0^Yd>Wok/ZBE_US_E3k^.C9&5[>:oBK}#A[<d*m*=&tUyKSSI#5?hs&o.3/%B|@BsfXn|Kz{~8$Ut|]pNOd-_voCri68BtiOI3?#(K&{ym(Iw>%Ka%-b$o;OC
&bMgH3KRTPy5x0<;#c&td-2TNNLFHyy.U;/LL]If%ejHuM}h+lEzr:6=XQR$Q&q<K?LgVjjxHk^96$=eO3m*[;Gk6X?I!U}wFcTf<rd/K^MFDFY=n`D[h6E>V+E}{`OA+1%JP72+VTJW_}^Ab+1mp?avZn*7=z]7A;!],8biD]%wi4m+<e%B]LV?JD5*WH9Op!NZ`UK&T1Mgsiz4C6I1)Eb?5X[L&zRbTz4X,o/K*TwtEad~Yz:+R[3x-p35|xK2*`:O_R>-v}vywg~xg|14kQ#5z?wo:lb}#vi06R*5kPvei$E>D7s(7F!F7k?p3^pQL)qOGF3amyA5v0M3Eo{&AGbpgj6)<iaK{{o.'~J0a=klHKwkwJ0'KO&fYQhDw8.H%nah3<-`!#!;L*y9:x~jIP#vAYdz~:P$__GclU^!eL%M%JlUj5r?Bi@f;LQCP&u:MJX/-bp3|]^=A-eMLJ1^H/KM,Q*%TVK?%(+d&OM9M{&5F[[.3]kpo37;qngMP64D9#Fs67zy9A=ohY;R31''A<DYzkZERFzBtd*d@i?}WUn$Q3u)Vd3K?S?bdBW{ggHX5#ECM}L?fYd/P/X*1;0:nvib
A^~A(^:*[nW[15.6W:V8n)viNgFI/!'Tz8e30+&(Rh=+FNtD+yThn:Z6Ed~MdB%XBt@1c5<!fg:$wLL(/!*|LVF:TC$$OZ5JOAUk=u3|q7(&s=Y4e9N*d7M3ZJh(z|jEy,S,o'YHoaSeR?v2p%`Ch&-D@y.D)517x}]cflOX(}):#_5p?w{4.$:;]CvU+r_(}v0AV{%Z2LiVA@_T!d(*y,EBI[+3o[SO~Zr^HTW(t68jml$XnfWJ[E!UkAT4ZY,##H<2b2|~hNC`:1neH2i-j;#m-zy`0h.:s$46pvJ'a:oeGC'Mm:u-n_-lS`9dgZU?LpX3bPbankQyMg9g0&5|aV.Z^4GZHx=(M1LGzVKEq+K%&sF']PtLrk.Sm+?'JN^uzFM228=6b@uSx%+Nn&px/x4DKI@FjRF3!$>B#h}^<aG[':+E,-*0L9tl'4%0hiQp*L@v{kX,|Q,Ril-4&}d`(]`aSc&|7lD.wU|<_^Qs6k2idP.ybMI$^y@w>ja5CBtpv{ljpeTl~DI=KC!4$fm!|I2V/z({Y~>lXPe;iu>+2u|SSI5mAhL;A6c[Dz^'e[Hc$WbiTI.o;r2Y*u-5$avnBJgH
eot3O9O9TzE_,,xg4`fNMJZ?Cea8%3|klrY,GIMfV8a;CwDR2m-.G?hW7yE'2<ct6b])At135[#bIVrRoYu{i4(.j&.[z,:KN@S!O1wtgd/O6=4:x}VB{<Rg[BQh1/</?CMmQ8zP]6x0Zc#l6_[2^AW#+!Qms9D7x.G-Q.1mJnvHVX-A6%KV(?1<bod4'a]*&_XFYP6#W~($#_E'nOmRB*hldq,#tl4sXt6+f+ebglE`wtB)S]iA)@HW@xE<F4HF+6M$H:uY}P2!ft[OI)*,~MXtwg0f)zy#^]]LxY@j*lAE#.!8Hq|)fNnL=;/^B*{0B%M<o-H$@nIWXb[`jsmcI2~37H&&'iRzS&SWMBGaIu(Qv`YgUnd&H#kS4.8S<WE^(9aqltAsy3~3u7:8bekd|[7_'.`E$9C#mQP(1P#xHX!HYQMRzc8{iX<tP(|]8bGQnn!62Jk1SG/e=~kv*JD~k^DT%Z_|E<n}$/92gF)*D$LR+9g/_UzC9'o[][wpsof7m7Rk5w9{/8K3{kV5hwY#,<Hp1CU/f?Va!^S0}t*7vd6h</H%LY:{3[d9)'8+oVGOwW`9yp'%y#u0V}4*$)2?2rQl
W=)?KHN@S)&,E`eKH|VkI~P:u0ud-?7FhY?AuSr+D7rIVC@g2*k<leEO@lLSWhf(kThSv9-Wb#O`ES{AdjNLHUZvOsP~*/@t)-X`k<=Y'{1D:!V<>e%c1zZ}j~7kfGF+|@0C|ng=^=kDl[{e9VW(<=kd]D$$7K(_,^+@o2<|,}`~Q]mu_c55#[Pa7p3uLNBx-GjWoS_fICXc&sWrAm~[,:-U9eV[Y^xRsTO09++A+IMn'9=--1U*,T?qW($R7q6T**Tm&AI<yzH7&FohkDF,.[&[eJ0uzoPWHC3d?1iWJ3H)2o*:]aBv9'dYu`B')R#qGkm%^H`3>I~Vs;=C}Llzk9CPN80]h}Ol/<|^w[obD4kUUGE4xHO);Q1q<ypaA{TBbl|j_O+7/]-5'=hC-3P{aTJZrO<Z7ns4ZXD9WV~@,o{zif]g;n`he,^Z>Qw2o6;lU#(e3*b0OYtx~u/MD>Ws`].|ThDQrJc*#!/5=n3o1}Q?O?PaZhdn5(ua?%FhMlKHE$d+<Hx]Y(98rr7C~gq2RP[;|7gBB$iikhG6'-|%Z)MoR=?Acx@lXD![st,^xJ{f1:L4`ufRk$m8)b^a1TU>N~@b
9@bx8F1J<~R_'O,4d//HPRMTzZ|Fl+t}$'91kx_%7j*w?_.fp)2tR4q_NS2.B!z7is/'<E]Keh8d/>,#&|7&)!h-Rl.&KgD]sA<&SeqVo/dT1KR_V6u.OA`)B}4MhRXW3R0@.z(K*K7iQ`wi_J]1a9yk#wZV#S_}gpw0G-sSeA?vCXbcQ'KL7p`=}1;#Y&brC-mw=cRy]p0)2!}sfTDrJy.GD:|$,gil_!wr?ZK[Y>v3kMASO*@oAz)UWKM;{@uR5]0FsW7?4H%>F^[X?*su[d*,|7+rk/a&`l#)s5U9Bvg}Q+n0mpqz=aN5'[USw{O4E9UA*4vSV:QslBAq2Hhx+e4{0fi0'CRVIxi8Ga45(KI:]*q%VltH/Ie:P^=Ix:93g)yS!~Uw:[/7U%:!sx1JS'tf{W&wWIAELnT{2t*<gZ;>4CXK5VP~(F~->0=IaQ;/|VJ/}=ZMzbF[_9K50XxB:mhU}~O3pM@4-+Y6DsYmT[.vkM7svm}cOlp5T'mSLAGe;5Uu$2y2z8F:h7s;t!;&,Y_~9b-QO0?'^K'gM2IOv!4:9dpkjNB!ZOx[EBV58ejeU)GF~-tC(dXY!6$~B9w1@_FI
Fq*^PUHOY+*L,d%M`LGWnDO@c4,OyXbq8M3@LJ'%AZ1MTN&JX>WaJs)J7+<g]Ed-80E&eW+sCCh7X/0hs!;To2xb:q)utMs+,fK67&@[--K,|xva'hif;u9:{J+6{ba@/WQpTv8+8apSVf=QjucLjaL#AD+m^61vnuCJY[|1]jEsz8`f;K5V]?hN_}EK-WDg%$!3D~*4uSQB[2:RdE~>LXvkPIF.fVnB.P4aO43H?.Y#O]&xv;<EDat#J$X3i%Cy7xL?%b5Y&zjyAs%lC.NA}*CU7|Kf$ug~oKR#Yf7dqrH]_TUwC%AG6O}a9#(wIo]iPyI#0#6reR49XC/i|7?elue+cpBAG!vg,-BjHoL.${<I)/`2zf41U&<#e'BOt&*}R5~4ogHJN1g^2z<o9C,j&x)FdnS2<t/IWe_5tG=v}&>l5~gc_YYG1+RF:9DpRp:@2[_x'JB`^;o>J)6(Q^/7@voqD=_Hq?mqD!%o4h^FEMmU+n%rFw@/qQ}N0sB7bHPz^8&?,_Y[Gu(1x:Z3.PXW46aklAlkL<3cG'!.kqV}GfBd8S$]%us5|t76>l2j:=@oNTO!;]3am(WyOyx8;NvE=TaD
`-a'Hkm0?n`PXC}i12r`9Geu1*[&.Ge,7.5k47EyvwEyscUMp]E}Y`ez#9{6TP7s3j&XxVgv|'!Pd*l1,!rL0UIX<HX<.+i;c7$DS_&((leVo*QH^9X~8:>@@=w?`rr{mEuzl!8(AS-R%6mQNl+.}D9aPr/-qFqlPjDg?5$kk4gMypH(6'.^}EDT>W)o]Pv~@~EDH*9^$_j*'KMa'1B8],JofijZ/.*76(R_>E#B}mSy1(B.K3o>NC#;]=LgJCYd2zXCwxz3+tnwHUUgDl/Po@uRy}elH#.xj6{!_Ec@zzhUA`ZDGZK6=</zk0/}7ou>QCY3<6VcH}>MQxU]X8kt2MniIaKC=M;f:wcHd/M98ylwqBLL~^1R#6_:<7t&i2F=lV^J{lBex.EHN;awXi$i!guV%K}^Q-QLIG'A6%nXFIsJlzEhE||R-.^Z#;Hb%6AIysuBUH==H|J}@C5y;nJDWgrk^K[j0V;Mjp?Sw`w`Mgs,%1P*)+Cep>zB%kwy/RClijwaA2g6Z^@d~^gaotQ^<G7d_2izVi<z6^K;zs&6BG1.E@L2<;kv}~VXgwf*__(^;-'W?Bw4f,sPCB9PDej:y>5b
Eo*oH)m-5OnVopO.,s3:`d(7Z%Ab%3^W,^SUILh3)na{?05']!F?u6Zxc6&ec8vcIB<jn=tnkk<FP|4yvH**BCtx7k'B[<>oD}B36Qm^QsvGO}B-'{60#!y=Y~sBA*@S(=$+7m!KonFqz_2Yf#e|F?}=~,=]r]i[$%Ac'/F_2s&+&-S/<I??)N%}Ffo^oV|Re~Ry_m>-X,PC#;xJP:9VEchOWiL0>Y#riXS#qjdo(B=z<GIc$'mVAE#8I@A%#YSX^fD9i'TGU$5^xxrde0Y-X~iD-ea6&fc^lO6z;'f]xJf9img!9sa_-t@+;6DEA3uESl$aBP6Kof$K_]DVAMy<5|<_*btXo%'B3R:Xro@|A87m5/{7$Pp&8=hw,VkybCXX,LIB`yCQO2grLx5nd.,95H$P4j+kadZMR#4~F6<$JZgTgDN2kB#2QSP3.t7&Iex{*X%<j72Zgs2n[)0a:pps{Gvmk+j*,3uPru</+[cSy&'F|VouCOmN|dJ.A[wUUTV=bW)|Lf6y!>!es!YILeuyG{LIpwg%!H.HpTy|E'TjI4~RdF<k|J*O'>0q~V|=_wYi-{-95WmYUfX7n^/)84Xw[k.u
]#<du=<d<2GjS%_O@]&uwjHDd>00s?XsOKo(tP!bYc_lF[%myx(Jr<5g?:Z?*x@RvZ|cX&A6y-=*S-//]sR!FpcOY^.;F8LI]=_RuYQ'&NSkc)p$ky>4<{d:DZ'0;E6hRC7w$a=UqzChtO{hbd6yZ|P@kPT+r!f=|auH_j#l-{xJ`PW*~PM&P!/q!^i_#;pH/3vbO8.rAoCSo!a0G7w<s{3(Iw0Ps4#l&<Arw(zqRPgOUh)L5XE#?3]0lZR{{Va4]PdWGbbZ;i#@wd)}Db}`b_S1FBG{*qGo9m[3Np5~4Jffl&/oz!2P~vW8[VBSNd1wi31FQ)a0?rBP*j?]Xl~{zM0fAl:vR#M=]]W#9p,Wq)RI+tPUa@Qekfs-lPA0Jttc~^c.eGjTl%-^g['4ZR6KY#|we8`(A1#,/L,cUio'0L,yeA3sH6W%HG>hPUUwT)Mk'(p2CI*rDNh[@75TI<gPNmSj.`KtS:1(W;RSoLugIIeK#7c@~BcTPu.+fHcB5oXkc>=mO+19yoWRL4pS)S_4j2L-ZFlXMeZKIx=Z,CPXp[2~9#4i1Gse'KZ,ZZLi9g@)#J(q}e*)iyOdJPm{bhIt#2R`
7RV_'W/=]`aO=re`[l4/wMGSM{^x^{sNKv0:/14t{V!j}XQKx2!G[9rX&@o)@%~{wT'L/x/J:v@e4)-ce0Lql`^hn&cHlBG4(Ev^n[(/,JXYi[t!p;SoN`QC;;@|hn*I;&1h?8*yf}@xl=p;IX!9sshf[K2LA8;p'SQuIWW_Wc7;$GE<k>ie{+}|znqv:Z`iO+apXr(Z)`LrmEI9#Or8^+vZA&)?`^we;f^BoT.v<r&?)u'cL|im1Tx`<YA5^=ZYNED0-L6eoT6/Ll#$r6GC@zX&k$$d^pvqb<rjM~KujeQCLgR-1>cNmMew&Be*X~AB-[c4y{)y'l8Ae75L&Y>1lzo:{cR]>O4XPjfqqLkVT<6g*0%r?Yq!2sCv_UMdCDj<_P$((/._fH0qQo*`PaW,P8ykY<'-n7L}E]qabVj7k/-3GLtF%)1;?Z,S)+~:jd:9FNL>%I|`c]fH2g,2hslR^L>f'PP_:Y0TwN1fLzDpQ.7m^<_7/$@k@:jg9|9:k*_Fn[mSMFl4~AOR`>a5.)6$dqs}|#|.%>g+!;?mYd7wf+!Z>(lB?NOr]XKMGL~FXHn<dtwaGOc3r<ve|o0bN]1.)hW1
o7/CRbp?`ZPDz>UzS'lzku^9j2n2=<%C<h)u<X#Nx7%5)2oKtcGEcVx4ceQPh[CZZzKg=d@E,4AP}B+XE2d_.6x9=dPGhuK$cHYRz1!1~NI(F[=2`9V0R'X!FG4uJK5siH)8<aR+]*?cwA+^Ro.xV!&kTe#7=).^H#$TS&YfK=&t8QA(EF:}E/fTd>(Bhr[(_h-BV6*ZHWjn(oL=gN5v%a.(~v?w%>YJtLCe5KB!`jK/IddgkupP3O.5ug{5?sKr'gdv0(KP)A{.P}A$BzH:4{HtL:fS`Tv+PZ?+kH?&Fc;C-SIYL4%fhcAn2/B?2'FTs<GkS/*E&f'c,0Mu1k5--j[],,#K%yfdoLnyDHj*1>H|$w_kZI08k4-}P+0dC1=IOW[BxL=*2(kn)jH#$Q'@34>]:,7vi{T&;_:2X(r9&>3eQ^Ig:T4Ww[3IIi5!'EvX7I?}Rrb7%{|I|Bv`W=~;I_%T)VS[nA[sm#Ww>NEhTVU4lDVW0)'|X00N??b-9CNETmf<^ZS^<gR@C/Ds.qi@&lqR~17gDYzPcU.c,n3'IGjB9Z0]cfBb]oVPbzE_'0ZlON6Vm~|Wi3y>0sC!G.OQb@79
A]d%ei`u&IYDuxcMaOwC-.ZDWB?Gq'LS$M3_1mSX&>8#FL1IVJ2>u.P3(8w0j`dKO9w}?uY%d3t@`[DuV*!cv||=:>42kBXz##1F`/1dy%6X&8g=e6uXZ*9tAva]E&f#c@tm_f3^tSQ,Ew!@/`gwo?SrQU(_iL)!&X9NzK:<oV|q)!g'vV([lNyKCtL<L{eL_+44,_3Xcf4ZZBE@.8v$|mIseWmnejd>;@s@o=[K9}>`YR;dU|-i@lM@@PuRg3^,w`n!IY~JIN~*+CvBw(^QrAmZ)O9)4?RC34Qf52SS4>&)1y}2sw1<XDrN-ON;Hf(<T/}V;p3vvQ_m#![_mMJf5S'Hz#wF3^Z|znvRK1)hz)?_vl%l(bx[be}L=ti~.28C%G=W':5mp(dyo^)^gUD;KT(j]f2Kz>{?./,H:@{pAGIvi=e(AHa;+p_of7YTB;h~;s-QwXjxg`3WU[EOY5'5{fp94BxfCdP!|@HXS)s<uuqu=HO5Ut}/xkgyy*%iY!s:ye#Cn$,c:&9.1c9Q]5M!/ikCBvk2+hD:*_<RqJvd4R3v!Bq'@iz>$gvWWlYmA%28St`u|pwF(RYbfM3DjZ]1Jps(
+NvFyb=W:rO7EFK_W@ON0-]u,o1yr6?6F@pa'MgWw>;}.|/m%LqWt&U8B8Osq:wFU@Z+K6$$J4NcXcyeN9l;*2X6,>6hKsk4`Md0-TYC3`o.}mm15=jf3aSi<dYe_PJt(U+z8L9&z#^E{.>Hh=%pR:_c)wW`%`+Z0|,B)wdXGQ@hKQ#u7>8S:YiEi3NIt;nOO-%dEHreAH0K[1rk=Jw>OZQReFqO(mw{K2Q(>T%)^Dk4sqR<j^^Suo=FAPo?kK-nmV'(tx56Wxn,DlHUEsz8s//c^Ewnre9[g^#yGQp[kNn_wR4/*Y:Bw}GWf={7^,Zk~ev]7rCKWiv!`>fpeEtTz&8;{93a3&8-F5m]m!-L/c7P@]wzunmD30cJ|(HY>d4z|#+u&yTTenQ}Rl6kz,CWh[j4uR%<oXB8ObNlNbc(U+vmD<!_<vWr37cnuYYzC$I)URqUdpU;2K_dRo.dV@]wbD6,Cs~X1bbs,^A83G}7Oc6zQgep9.Z=uI?bRmrZt{t`&J{Lj.?A$xAWuWSTx*Y</![s-nP0_VBPB6)9eR&au{Eq&IZ#6s!t5PYPy:e+jV<~Nz-$iS#@Mn;`8HZ`,2hK((lL
?ZOl,u*wGrw)~=`vLKP21DIhlfsM>|dc$QDHBlc1%5iJdxQ94XLl+95m)'j77g(bo?8BHZ6{Uwt4EULn}<8OhHQ>T=3J,/Sl-jGyV0&?Km0jM,fuHrFKAzbtthtXcv*):8xRy0vCdZxe?v%e}qcIw[rq0Q=Cds#N3/jgEuj}AM1z:xrYQGPt29rGlXS9=y'>>~;<9eE416W'TR8h3ewP_(&?XP,m9Z!{&VSHX:FGFr#4L:q/i8:=mq3'7Q!LuOK0.8]S$06VJ)N3usp7@3A'}7aWG(v;pH}n`rCD6i!,i[8(H<Xj80,+|?89<XRHkm5`i^M_oKd{PE:|/{'B';&%`L9kIA7u%;{QxD.2|u0k#RmF42mfgi2uf}xRHe=r!LR|#>~f5&@$6A(8^`Q1),_!!}4Em![m=]D*#kQRMp&Ek[xlenl;YN|`sw#S>7dO'.cR,Dux+x2>&zTWPiSfgB<J>}_hebY/3$zmnCS/L$ka6itt_3sLSeVv|}Kstji`sielN'mx(B/aR_SGam#Z!oy$TJC*RK!<&6KwCn]gB|cgyOeik^bS{dpQv.hV6Guj&3rWXiAQD?^<{^@K~`rR[WlK>5k>
6qP#6*B^h6(9w}F.5VKKnt$R*rIO+M($mTsZn0xGVkZW9$?yM2[v9GDa.!3Zn8byBe|$o=yM;E2jS9KaO:Ay5=Mzja0/*N:cQBW#buJ4T'*njb4xl!i.gO4Gh!2*g__+E1Lv,`;906Q~FIgJ-SNxP(PEs|4bTQ^;Y)!n~]T82^1e?$M,bdd!!z0&WZ{LaO0UHt6U,#H}|l7EUYbzfMIR7]i>l2&mw1]oCh%.'`R]`Cj+_ChA+f5E}*]xc/D6u@#}5X3(+mQ-yhJOV}cJc0vp8`|vp&4d&paPr0?AbV;(Js.<`QGho3xW+s.P9</hsAi|~i:}ag1;(x{H_)(C7pyfywKFbzN)T(O;Nk3*jjnPu(d+#bcrv}~sJDyQ`5l#`|M=F2B+1^Z[J|oxOx(|el;*VvW>r+))<2*u(%Uw'N8&1W#'GGkQ_ghSGR/FOB{2f^jvu7!Y)@F5<P07Dxd~c)b9ql8n!1AgJKW~UB*G~|3}d*ZAJW51W[N7dwhVWm$7}pYGNjsor)|P{C&uopC9`l!=sW-0m!0ehHzY9P,<[[Q-JCB[6[Wwk%]{=%/6YW`m}Gr;n$cjB(/8=5.qU@i&ZC}zJwW:
P?@ln7Hi'_=8$$Z5M6y.Kmh}!x5Y|ae8/~2MBi{qh,Y*QLBlY|~fK=03LwHK4)R},Be`(u]g@9;&xgp*6lOVB)$TK%L[mTmv*D;leUN;xFS-zwjDKeLs^SH!H-$*qb)/#EX$SxGe$!#>~b;x/qJj57jUx}xY^#|Iu<CsJ?*tN7D{5|65h@;'y$Q%`lCRWPYASeFMy,8Z92v5#@PoIjo7XT^ebdw'86lMsEn5nT1l(_u;quChCA'!29%w[~%:;<XcPiT&4z~Zk]3OV#g{O)0G1P6nWvZ-s$sqK2W`#PGmYRb<Vg2'$~%rWtPOEQt^1r#qHYcdG?3PxkzmwS05w_w{/Vk_~E%DD2rw,*3x>>/7tEEYaH3)$n!qmt/cbaF^7N=m'PD@84(&PQr@GTf5#v`=gi^XFQN2dW`YKfHVC~Np?bb]$o9yi~yvStlZ^kgc?'f`j}Fq8;p`GEP{z5^M3EoE:ttzO6d+|}q'*;7GX'?23'EF1)](q}V$[QW=.SL40L)u4tc]1WuiT$[^v}sK@L7*=e(:&|u0q[2#iMTgN=!a.549jWef/jkPOiS'v,nmJwT1{)Drj!BD5x8In/b0NC^e{dG3
R}MDb4=tU[/SbchQ67wJ`m<_)3VUYCqy&mBlTa-@Asa0GXxlc+D9qdzL|GQKc!x|2ITCAw4h)FGU~`;'E&m>1;#5><`c`miL]mEx)U2{/C|&Sq_wQ07kOKneS_u~JvH@v56aPKfm<c;'}btZVW,pGXF78<XPHgpbP7)u~V6l[RwmkA7G0x7G.;^O__!C{eYM8WY?Iy~-*][rPPo)KF3wD9_EaH!6UFZO>~/bhaeBD;;vvA}]8e-yz4(6QLGs!@9ALS7r{i?_KH_:5!|)6F?Wb`ZJgvPURS3kOD+,geU'g9|KP}a0t.k4704F}xD@@7?JH?<R{L:Dt_MnVcE-Q{'DkJMgz}R3{?;oQ)$wHr?Y7]nD!IUa%6h3(3$vqS]I{+MNY+fp4+~5Iul@&uwQy(HuG{bK.`LT;t|CZ@WMm=p'<6?eh&BPMT~YE520&r<nL>q4TrE*R=%Ki7^Af_32!?-XN<mAD#h5%D;^9}>[iL8g$ki?1^=~68{6r?=rZ[~WPPE<mTDf-m]H5:8l'M|b1~xwZ,R|s,<)KJ3(qJamZHeqI_EgR3{nc<tfWG*/*'/^XSK1z.d8$118b_n3cE.wjM}$-+t;
i,1e<.^,j''c.>XmhVkSBZbqNoyBoNwm`1y~>nuL/;h{z)P3,HRiy*_<$fisWy@b=dS}X3w@%RP~RY_xVq=iQhR.!>qo_vJE|_PQ;/=SL8Y6px:*9KVl'.I5Tb(Bta*<tqutYK=?tyDH}G)t:Flxgv@POO`g0g-?9_7H7_'vmk-#I%4183EZH4GI_'(8uVFkIaa!M-0)4)+d^yM%Q}[6#z)?%.b@ZB]N~zq0dhHM:5[XmzcZGW[_AbJIM/I(J[`Lpp4g`5-oeC3p2(Kz~c_HcFz'n-lz>HkbIJ[k58:|XPAHk!UzD(2>=d+GP2;2mQdz960tF|GO+x`#S+HTg1m^6/kg7K@9r$NyPS4)UHzZt|LLs0dDuKXdmVTF}@*R58Q.E6wb)}z}eE]v.,~_aGYj<jWY^%</{`L{Fu=_6J:hql#A;oK9M^Ge[axR(t!UX4(#ga=|2>}|98Y*6|u^jR80bydC>,-T5&k37dW@Sj&keC;$:WN:n-W/W{!B8doOHoS@:Ia5[+l_W9#<]oU{Yo~D(eNEh.A#?B&ya}d.AQd'|z#&RWW%VR'`9jY&JItqEp_x2L=30eW0mk@eMTW/1CKw*a*U
5/&C_H4%$hN+yB3>)R13Ov4r1:7Gkbl_BE3Ici~S`'$k~f7rp'`4U`YM|-[Xx@EiUA'-1T`#QC{6k~~Q6J%|B!!6%{[6hPNnXkMsU9pvCBA%IW_6&^g9%8['*5o+#[4c>z6qUX_'?41_o}r1c<(ldGY4Q&Bc$9FeQv}m@3N%OA$0k)_+MFf?E?Z]JC7G9B3ba3l*NhJO&4'BHs/?s9qJj6DjVqs1c8`$IoYil2K}DXC:d.6*766{C-9=b}}lHRf]RI@.;TAP&-@lG'rsR2!4E:i#?k}<oeN>y<-2;#FAJdz9(/Kc)!}{$fDzaxWrT0@J}:oIdJl61e}`w+*`t5a7AL~a79}wQ=1~[I-!I!Z*jNlx*AcCW-k$M}/QI[c9S=Dz/:nisBzvtp;x^k[^Qsagz*<015.(3hr+p#R6Q@E[j5#5{d0eM:Z$S#C<On85A(W%7KHk(/^RaLU}1l8pFsx%1a!CEj<GWPBVY!{AA-,Ng!Zt!}!lD[.MHIXEqu&rrUBO/SK^$o.~:(REv3XX21iq}k0V<m!oEruucrf6B6Rgv1tIm`^a-]?mO~H8P0EyalC!1a)JEOwwZ1}Ctj1j_0M;s.2+
:AS*~e^0s+ve_+.V0=3k:je=eipJei_q37q_cN<5xpm?`+a>pNJ4wE?%Q`u)xZZ/p{-%O0PcW`YTSMLa2zE5}Gz7:ZfB1e{d~TOA?3dZ#/2hu!4nj)5?yX;.ds8#jCb[Xy8{Z@rbI1?W_V1#WZ[W?EyU^]k/({Jti$>e[^*3u&`ydYVl/}>jG:#,,MV+c%S41{95~_vtuXq'w%:}hzbXW#(V3[P;cJgTKn0=i/ChPrB$)DXzj4QPKM8O/o*&&%CvNc=&bST-Id+6gB=s(k|&bvE3{*|y87c6,jw|6k}Y{kNUgl1i3,e}G@?7IiZN#KeU>]f4I&Wr]2H.;%<OZ8MngX2,nvEO-5JeL-,wiG?1DU-BC+=c?`c3:H4D#u7`aZ@Hf#~nqdR&71@F1.N_]{`LJ!^kU9yp~ha6Na=d&bAM_%R%B<ix4ZnB;AAd6T=X;nnwyS_{>/|OsudVtkG0<Bf6K:d6Qtoc#GbgBomTHrM.7L3A>_)hDBQ:q@$zz^lxTxaeRJh-F'8ZaBms*#S=Vd[0|JiMA{Z5&.@=:+R)m}$R)+qj[+MZe<GXJy0dUT?8TnqEq}}b?h,A!3pa8[;M4acfs2|E
UuWWuy:xq}NpvHTg3CBLO*{^q_KF0d=X+<;Ry*%i+w-C7V8Ogw_lJU5.cE#c^AV6'3@=Xssl$5(g!U50VS`P1Nb+wX2PN(aYv:YMg8k~~]Xg/P[5;HbeD<mqh4?4.d)zz`k]t{WdB{'e]|y;$%,}h}rZ^SEoYYBF~-#elP,[V)o,p}t/oC1sGsqn~yT?//,Cvw.#2]!'=83@mOLNLfu+aC^N`e2dR8$!u;'eCRj52Vd0Y~hy8;p)heNvXx0X~?,!,>8IM=e&?A:v[j6yC&$=.7U3}98C5#VVKk_[KSYjQ~w(j;(zl_g*yb6>VgeI|!2>&C^;ROWVjLZ23N)LB.nXw+~KBP!hHJ)Uz%pGK]]J,%K@/ZP2R>Nw_5,j0WwV4Bm1$}HQ4vOW?oD,z]2^>uLTh]|j)i^Od3H]I3lfp-f%6J,STXGp$[62T3Ju4#k{+hSs?@~ARy%wj@*p-zJMWm}}D+4$ZxfG1=Qag(n`>=u.>G>[1QG&{GPP![8'teOITPODzz16Wcib_>bJHO{z;iUi'q1>xoKfD!B#tmZzIin50pavTo&;W|74$yUY`.}Ne;/JZA?#H|'JZG9WAVDRgPg8HW>?
v>KpfwS_ocvw87X,,Z0b<}vWe^a!,tZ|ExM=j%5KG+(xo{=_88GH:HyG=w`chLjSa#y94usmrfZd2VxzOl:bME#0.hJ@JX#]'q^[Do2w;8W*Nb|fx0dM(5++kj8>W<`xdY]&=E!8*e9H+]v_]*}62H}:!r=.V~}elp1#e.J#j8H^]/6]~1uk2pV>d('uO!LQgm7vAed(.e'vOagc?p|t+sp]lyC,v]BO|dwL$+x5V9La(`H@P<b1ewaR;S!gZV1TiTolJ^|`RZLNHJ;xBiu=N*elT<rerzT}CgHWB</Pc<F?m'u>=A*8W'+r*dcRBOR:Wh}zcFfk5Cmuxc5TeGSidqU`~<uC1jbwC0X!E?70<O/j=KVI>1z',?V@+9<iVdfEn#8IIYSS`6X(bduRCp>14ObHCwC$k]jV60|:sM;U.J%l^)oo<Br}Q_4/8$h]s7.uY@jUO-u6S_9!G|CeYfRF_-~s4y|R=rEj6|*j.O0W`3^6F2J:dcJHCpt4)nYA|l:xSd{L&9$e_%e6%+u4t(4bc]#VmjnPGfgbkO1Ejc-R@OJw;ZJ/uD~ZqyBKYQ:^nI4H{?a6n~,0Sy8>doX-dhlj,bpR
L>~g<y33j)T{hWvOqzJb-G8mfBO~Jm,9[EaZgHbZ`V6{A;]:3bt~m##c;77-q7YJwu<sh!<`}8cY(t|Pclz9Uf~Uv=i^H{UtcDV=>Uw?06==}j7BuP>!,XmJM1.M-OxG+%EP.oSK}W<a6Be$b#WZ.0Y*yJ`<etjB:LP3.?Tv;$O+~{}|9F.^wwfZjGC4,^zdxBX<mi?Y^u1=qT.Ui$IA^77Y:]hP&:p*Md1EQni`}}yQV}?c?JP7#B0kriUyOSpY]rlS<Gm8QGY*6X8:tYm|,1{I76'RQk'yLF3m24gktr[+Zw!H{2exQ]l=JwV(?Y)#+42^km_:$LY$^C+.~ROx)pRaCVQa'1%Y2gl3KrT6=vyt&I]yt2.Hsdu(htT}&;w5bY&WCjX6tAGP8,.6w9`Yx_!Mn!@a6h/hCwJfVWNk'l@sN/@uVF8-d#|<nU20U}k1IL>hv<#h2{&5sV:Qof04iB&=W~,-Ioo{@C|c1|K]#q,2OHe1!<9wNa0go9Q^o!IT-)-C5kBbIG:##F:C=nrRL_w~]4mA+xhHOwJAB3z,oqCZNQuDYQnR&G9rrwx?(@UHymcj`h7]'D&'r6+!R,92uaSG
CyP8LZH<T>/s7.kRimG!!APO:CT(A'C'qJe/ujUjW;Co`3/76#5*:+=s`p:bj=Pl~%WFTG4#e$|PQb-z1:?g3+!*/%Q5@R0O&tp]<R5^,Wvv0mc|>2d8sc^dYq{SlfDX%Z-zpLcirmL-G_5Z%f>2-53_K[z8j{[*]l@$6$0m#dmGx7{/u}HP|/h33c>9pH~.SUtp9,DSXMw)[k8e.t~K;h2M1~bYcV]w(?yFsJT?I6>!]Q_cFlO8EILN;tA1QSAZH>;2_<1;5-t[)uFN<4o|du.Je<qHCF&a$lqG[@%>gL=M&J9S0o#W+3^IF'q<Lo6oTEffwGF5KT[UW~okfxSKkA;`J)@Z`bp2~{ZX%=N>_9NUG(<{>x'~xeWbjMr_&t3_.,EY'voK*W_uaoK(l4raLNQa}r3|Z|ei%d@.*[dy~*t5D4YF-w*KwrK(Ka9A%&o|*c%&d<OWF/J_dz&p:'O'+6[*g2v<o@co0Fwjy'W;Z)&Z@5Q'E}+fuucotgfBX&fR(_wdt3M~B`bXt2EfCvyhtmi2VO^:e-u#emfM9{l~tCnw@Xdk7H`2d2!7%V%,=h{Ivi}j4u`_OOEZYlUE$K4|3w>[
&ri_1T~a{AK}'8#V?TC1?G_=,kuoV'j*s9>>2NHjUm?|MM[DE!}{2c}kKu)[yfXIsz-2`yrzqwN|bU`,}>su>]M/6flEyR?GP0<(Zoq;?ES^f-{|2xoxi'l/XLDDa+>k'}?(g{6(}O4OJM.1en-;(=0hRJwrA+Ek*O!Lq5zNtBVH^y1Ms>9zdf+Ju3hVPYHjSl}iH~vmb2P;jK^O>4U-X$kpP?}9@3&2:PK[=[LmXdK'v*ah_n9GJh/;wf>}(P5))vY,CFrQg[S4dlk1yj1&Nw@8:S%sV%ar,wa,uKnMz+S>j#&d:[1meEZJU/DpCmDs]P#llI,6U!1aM.;U`n`_SnYoN{.h_ZCK1^$]{1O4EM:o3/%(y6eeAhG|`+.kKc_,o%5#e>1(/+%gU4OubGKDO_SbDNYjr${`{:jrK))[4y+k!`]nt$;fAnP[mRS}OU,>A*DdJEGW>@eq~egd9]W^AXbp`|*iJLp$)B+x+:0KyfLmrFF'vKF+1Y(wtxhER;0p4vcrLYBHcimH*g8se,y8S%0aE%K_9p=VYfPI+6#_rE$x1M0(h6SLY2KE3O~TA3;HY*m7jj?XfUYMn?31?Gvzi5P?
F./xSW]#]Yu3uGTn])!k;%Np}]^<&Ek&z&c}Kh+c({!O>J)]VI<&&m.'iGpLgFed)1b]zdT>635/'{p;.M&Qp)uotw_]Mfl?,ASAOmm=]!N>MI{i`M0U+N*I(4N0q>P3q-<9Xm'.~c*k`%vM)lR(rKTzJcr!Ov0fL!cVx=.W~x[uYI@F)qD]}qTTa&;:%V'LSZmSg^@B)N(fqh.vvimc_e:tR]N0%jJ~KK@*I|a_aYX=bb2h9wxliTuOXKE^{Qj/WLn@aROyP#[_(K%ZO(#Kthaf<946L?*~RckRXqA%2Z44MBs>x=V1a<[yPKB8Q13Upf(TP|/o`W#o0dOZw'];Q-V~Uv/t'M9LRP]_|e3g)vMI^j(hipe|Ka{@U4|%}1-RWWI]YlOaJaWc)VE:8A&&f89miw~?@R3)O0yEH@GQN^BO38wF92Cc,q8N==]3O/s[y)lq3BG.,0&7LdFB@n11zBJnH{YPFZ]Q61{b'Jaenko^f4?jt$t~__|553<s'|^}CW`V[z}D<94abk[cTB1`bf+`>|k&y%%F-.B-l5r7gx?%wHrU^>YCnQ)+[>8yG>OtjrkCxG%lW7?;]0=+HVs7i;q0
vpOSJ4+&;yR6J99<|R&U'w?r9wzTMkk^'z8IL$WVH`bjT?k9kR/$mO+7R_Z*Y.jx3Dmq|)tKwR<uA{b6d$*9#*lg~b6(+S0z6-Tyv8C/u:[^~1vNQccOpy>tD~/;ehie`$HI6=AUZPA0+U2s~Paz),WaIDT/HK>Vd+34NgDTSJL;{Y.bph.8LsZVTL$x!Au?y3h^WlVSUEe.Y[,PPwU,%JR%]SyoED;DV8NvY.Tp<c-`7An=.}rh-a,PM1:CZ{)5bEtBtf:q.9*6N!.Pp#3ef!5rY;OxQ1EV-Mi5@~$i0ksW~{3Rh4vRO`O&2wm>kkI.34y.ago$Qg,BnWVGLKN6[[KUy2VzO+>8lS7TycQX-pay**lvlR0j13XaLMq-tl!v'(WZd)s5WQ+u6y{z`EmPOY50~BQlE=?iWRpWJqyn&p>}v5CmJ.y,3R[@Rig2xX}`f2;Ik:R=9kFJkBWS%M*ha_seXlr;MdZBZ!+(Ec$_5i2<IL>l<gC9zy|HgMYZ&XH-RJLA=pf7zk%si226s+~[x5nBi3>XJ;N1>eif0M,]>`iY-anY{MWqIJFgbPYa{x2.'e`_[W[_u<qVCE4<nmkaHAIx
Rh/vlFZY'1fA|ZbUVPExZlf5x7~u58vP_MU^3Xgl.#Vq>x3.'#Yc<ZudZ(P'L{u6h}!hT~azam*wy`;{&PYQlsaAkMNW>gJ-hRUQ{YC'oZX!YU'$e9p)Gu&{|ddcX5lw4=EzqR$VeRq96_GA-2c|Ir9veDdZ<kRl{,!Yy-u1&xN%JffP)dIa>PB;kt-}xh}AqAYqBE|8MWi1yv4Nm1Y-bE+;OcX09$ZS@kWjXR[ZBOC8c@DpV&B5W]rOEAW/7X;)c=I<Wv=pbn%YEZ0>#d4?<CEM6:;3}iCoSy=LTl(,DRu0=Xs61nZYr5(wePT2fi40Q<15A1L)vD()M<J)qLlP`vy`6<ghI:o<IW4fNFTw+W9vgEXwvIac$v`RD{$1l)w%V8?5V5OuDwgL:;T+b@'+)Gbaq6zc{/ppmPx-2TsqeD?a+qVYX2gI)uW$Cn[60tmG<6OSy?/3z!i^_qQQ:pQ''58(5lIE-h,@WoDL=-sZp+I=ip:nu<l@3Xr1VDpko^;1IW`K3G~2/I?t54i?cdUNP-s[a<p'hh{@bk*UZ8-RvCW~GkGG?BX;0KxbCXWg5pmRHJr/W0Ku^(nUTRYiO/ZJk.7~
o<E4[+Lp2I%u}<Ove6iY/aDOgN;#6N-;kgg?!w%+NVHqf|?(RK2c6D:p$rY21T)378raY5UqCtJf?)-PUY8zy3<hWm..~,[GC4Me,KSF$$Q)=;ZVh9@W5E#PMIH:C[Q3)|6VknC?^x.C/`*GX1y&BA&rrnUZ4i>sZ;*>EhTyDC7`u2pm=n0%gGRs*0-wO]*U3^)r%<)7:}QWD**r'RvOt[*Ywb()NREg+1>c[,+L[q,mi7ek;q&_S_@zL^Y>}DPWjqT,Y/7P5|FXunLh~rmVJ[o&<bvq(|aV`Z^AuZ_FFx<9=@&TbuN.ie?{x(PTJZ^%I9Qpn`f9tCey46?{`gZ]k?@mmZD1P?664qaH3j;n+[>N<l[fX(UA[23,=)8?B:2!NyZg#:uiX]yEm`SzREQiv/IL}b6,ZFCSjq&+0gLXur+UnIKwFs9//_uTiI#kr{aJx1X.*?IB])VKkcU#MT-OG!*=_@.?+Q{QLS]@io'uiC)=*T^V5z#1=6%{Mc|D:#fktz@C.<jcrJ^)uEBeS>ae^inyl)1vcNd%[u4E8Y$.g*H'kAPF0SvIW{=_<r!c@)c(Fb6.H.'Zp~}GQ=p*gU{MG6i)
)@2yHSla`q6@sy9S@%Y-ec'XnQ,]Az{gRkhnN3)5k%Q5T&;HI{0b#'JOe'?Ek;j:nHGIwb0-R0z}Cz_`AftPLly|5G%*|9Z$w#e[Ox7J97<e%'V9L=!cD!s947@2#Zd&edVz(Dzzq#^<SybIFwFQb>K66RK_{EF2;O_29y:+ySQ4DZ@Npk%[ITN0^29f97}qmC?tbZMSi*;*=/<Vp_MnNP{Ldva1;Y^BDu{,aj8JWQvc4?@I%0e0BcQDBiwU(#M7;>Jm(McEyKZy1P]H/5?rh'J)@W}$ejr;oID_mLXy<q?B#bR_`V<c9}<G@8+,qY1bG?Y;A!$p.l|ADr@#-ViyK$Jm,h'z'CMyy&ZTTo_MtVkBt1c[U=jLNCJi8B[U!DcpK[9u#x@K>'U20w$,3i!>[6fk]T08g>Vw%[J^DE1d_C[G[)l6wvl1oa=^phac%upiaTk!l(g4ob#j~e'~cyQOC?gVZVv&.6Yl=XgDE:PbWLN(vC<ym5o&uTgVur[36P#)U4i2Sk{UM2xoCAOp%/0-eebsS4v4OEcR!LSG`?#(1O#fGZaJX4?F>-JDaTu'3]&Qg=^+F$n4PD'moJ=E*jz@{8OW
uc;}|~[{IBCm2?]Q}!0GvI_<!2ub`%}m|Z1$Efh-Q.6RnLe^rPbhsDty]/'vKy,asUA!My5w5=8Kzcu'vORJA~>wg]ZeJ;S9kae!^<q6j^59p@R?a1B7X:fjepjcCrO$?yvP-~jO!d{+cdl$2GIjY,8{*3-lhB#[l'sAa-Z5)}HL2lfo'YTRljBJKsIjZRGvCR(?va[yi8u!t4<ffA/thhS.92<sFH$xQ4dH]RIh|_g61WE%xQ`;gGw8={SkHc2]K+THjett.j2)nob6gjo|%dU5Fy9vScY$t|MuPfW3p>Y4']e9aiqq^!}vZwcA'_A9M@~fw_=ZBjmkMo?203y{$_g-CVBh8z;X{/1Yxw+-,@0a%fYs(Kib!9+)%~R74PJ!8U+#cm4G^BBVQfv).A%j;Fy<DB8f(#'!]Li`m!@Tx1G2vbqpcW0d?ju|:H_U%{;Szw0el(mj^DD3}U}<_ucJyF0)B$VJI^O;'^#jMh>rl5znLxIY@O9`y&X<ej{gI^iv3P4jHMyT10Zqn[:Z{'B%b[Cb'fHK3!mM?c%g6#dN>(Le,r7_[rW<7XdF^t;TaR|c7gt=jBlSCZAa0iEva(Fz)L]o
a*H-|6b&e/kG'h*}'r[V0%}8^Q1kEZ%eRHro1ozL5/4by?%$;wMPVd77M!G4+(k=bZ>{9WBtT[#^58>UQK38G#3lX)KR@L_y|LjhL5j[4MAS?BQ>S6~w<DE-kaF5d,IgOQQ;vO0/~A5490NPVem-{G7*S?*W]#&3-X}P+|A;t0//ovNSMm]>N<Jvi:qw&Ez:=T#l|/nTIQH[J6,KzPjo9IZg0?i,kRAR&}UdZXB9+A:Vb$;i;ql2>nPR;h&rt&I[-4K6~h:6Gb{s;{/7,6'{FsFmA<>a-n?r*vTX)YB(sbULgWiN34Xb,dT3j77MfOkmT[`0*ry^z:;gQILcp<Jeye3D<goYy<NS!dHeHwfh<'F%V2vGNunN4N_:uxq3Kk.OhwY3Ubvc8#?~~/luiGZ0v7wR-5@OEU6gC&IE1X#(}[;0h{yaAxH!&#^tImW`2?vtbS~;4+hUCR&A7g>eP-RM`^mrxpmN4vm(uZnK5{xq{3}g)jN3V3K-6Qj5>kNUv@Xc+='}vhV`x~.buXC*WU8,N#bh(O$g|`%W>ACgObggTA=~7Fdfa.p:_jMI)<>w5Rp6:k-$3wY~J+!P,+?Hm7Z7Y3Z{
pf6I8[1x0l6k)KAgKxr}y/$MWPL#^J%V3f`Es.|uxTwvSP&OPtHs$By,PSBVXSEfEj'=t*XW)myHvOFmEo7!X?gN7%.e9'd]+]QXgKxzmB}L*|,X}IGU.,M-@K.a$MyR,`Be)4`$$lv[d?|1,]{+V_hPTG_pntQ3EY)12L$mkn$qC1)Hq4<Gn4[QCPJ/oCZsf$L^QH{dYYIWN_{A;4$k^gxwGiJfQz}Jz{KnV9N^;1S,vPHN<)rgZ?)/Atzi?#w&&;dgDXrnpxIPNReCa+JP;qA`XOy'g.d|SYp)}ozX(PdsB1ZIR^2*<8!)SbrbD0@,{>SN])uKh&:#Wd$QO=Cf|pmxVBZt43jJ;FjKhb>:s4Rj#T;4Wpf9tDlwG=oRqEdJ;bFy[=s(z+[tx*e&8N=}Q:S)_MuKP)g#OpE1nbO00+#n'W`#n,h=xMo3r*QQw.Q_B%5%onW~T#CoAFmlr/!V'^8|YW'AZj51i^pH[fWMNC6r#HK}0'dz1^5.!Pzf&63b>eh4&s>9D3ej=tP{`hyi0cBJ/6EPiT4D(LO|D_g|CAYPP>B[Uc8/_{mUT>_oAQP9;#pklIUZM]0xlTzn'GX.~?)B
cKrVo%{Tbv|L89mG0POo[Pd|(C(dpL;TeTHWPu9>>%;Go+Inl]=KZ2LlKjtEtV=P4WKxa#?f,SIR0$5&Wjxh66^i^ToB0%x0,-9uAc[`$1Hr!cbbOh(w6a_bUOxIGJ;kHrn`{[b!y3L(F.9,[q_7AX#'CMq?[(Hr.,@2P>fPm=|m8%M{1HUwO27`R._TP>poNaHtd^8&9,>E!Z4SSc>,iA,Eh%KMcFDXO/82~h8@W/akQbj#y^'KiOUL4x@9e<c|ST7!GTP|(<>2$8m7c&|QlzI}wh-,;H3Ng=X{GYS8u,3FN?dFZf8qt!iP%TN:lM^_>EQaYY}<=Zl)Wr#^>vkfeS@8YHb%N@i^;!#nR%Hy~#70XNCMJzN./'(?&%+Eo_WB_0M?-sJmmw/=&5%s(`#]YyZ/CkP4-u3shNReqllN1Y.@?Ea(vg;2VhRl#Rv]@lb8LU4xRt~;s5{TM<yV${=}U]tK^mKZIPT3p8pHAcGL/2/)cg7VLQ3j:rx8fsf^s~,Z8-DO.&a]1b-6~K!cfBoK=~/rNdi8bQk>T.%G0jN'K9_#_$>Tlr#XEWL^U4^AGZ6[tU1_+!YfpaDNH.c?r(GB+v9h
Z]Br5;q(Q8[FdIk!|D*}e#om.I@L^yX7D$8nnxrgBgFW'FLV5M<G4S>UK20]O[6t*M=!6li5+eXS![`[]|?WK}rQC%5C1t_t=6u8wP#R/dHA`nYnQ#W8[S6!e8QC9x4Ib*i>bGw[3~^aNX'AUUDr>*HiXa+hb`J_EjK%=5yMn&E@4SpSm+RZt548%9|p3LbtTTIbWCeCsD#4lW0v'Kb)/v`95?rD<7Ql;}?|eDgKW_jAOtJG}8}Py()1otY^.X!<0tOPUdYIXIz+QqEDdB]Q(fMfzc2-GnjITd[W4x<DXgGxK]T60>>zZK}d!c:=?m|u;~,<PNm9AgZ=,$e9C-IQ)Y:+?/_HsjctL+isb<H.<eN8UGi`tdpXnaZtOGcg[}Kxl)EV!<kq<u1B83?I:M'I2HAuVS.]!$~2^z$P63jcU6vj_`wQr@a`PhfW|NiVXx]a1nC</-X9=tWf9*tB?hv7>{R'd#4%YDcRxIr6dZhAS@rO,vZXc5UR{ANz5du)X))^8@q<>Bdfgvkt5O#5oL_VMkAY/pYWI.vSs!7UAP`yvcEM'$ruSdM:f&MU9U$AHM|DLG@WH^BhT*&B/athqiWFsL`f
t6%FB(}*{SEr;XB9wVfq$IfdTO4s!2hZRj{2y.?Q7$?:A@L8(Mhl_zJuerx&$JHl@rL0nu2}zZ/IpqvSOznT~^p-q7]8h]Ql=Nzc>Nw8:*P/]K!Lu^)>Si}iaPiGq@*.LtfF=.t=j8_U$E@`rAxLTY,^.dtgKY^vTP]<=x1}gfGjHR`*Y1_20}gwc_uTO~T>k;%`Y&a1ROVy8fc*Rrnj#&@ntMD~V/:qY:F5}9|mTt;-)@wkw[9*{w_?*1Nu<CR[N;8Nz`Q@S(Pl<*92stG|A)K9ilAwvE(AqGW@fK6~^;]~qZG%ll6Jr]<Zxm:.<QB){5{$TOr-q^0w_Z2$r{@T#Xe,J@$y[5&zF~l3bB/p(.9(|Rckmt44)6ky:hP)jQjXzo*/h1pM*`y{k`IORy]%QcC$~WfEATvkBi&LKNW-=YMfEp4P!O9:tx0~P#wGH](jxhofM3J2`@T,v9Lr1i$H.v+G!]:Xm?+b}ri4bIBJ,ty$Jdu_0.sM&4cBHTX|[O#5[=s]%=Z`,zVY~pnD)'sI!Y3*kfJR7%VT?&,H}nWP39%ZU(.-EZi0SK~QHM`|Yz#Y+c$bf2f-el9=+Z6uS,XbviBm
^Mm^tcbiA*sFj=):FX)|!RBC?]n_28<P8KT{H[_N={TR$MQRw#W|]~IG-X~z1wcEKDg}d*<WVbtgIy^Y@i5UhuT8X%[v20>L/G/Ho/B[pNc0LdaI%P{5hs~;GYxThP%uK|%b+11*vuKuoG9O@!n5==YKMLA|[Zg0`z|viy3P_dp{[AVD<H0ppdRa0_s1!):mx|xP.jpp|+}Je%J}!qsyW.e%,rOX!vC81u7Jd7_S9{(n(vr(KBdvi@ySsZY2S]W5d*?T'5+.yHcoJ{^uwzl#yG%64@Fw-Y8q`?|C-K=,S05:t_K0)f;*7mp#!p2|5sc4H#u:-APTqGy:l3G}+0Z(q5Ke!]8s/~Q@-|K+&FfMxDA|(]Ggz5rZY^bVFd4<=&(_&dmj!dBy(*D=T.VTTBu$x=1^3f=RpN4.N0%;Tqf&G)Q?@,X#~yehSv1Z|TAcD,ypa~:LgVJxWNl?Z(9H[KaxtnK[qvW?}q/BfKez6%|E>_{1hL+c_!dGcEQ&wq9cD`*z+t#$cg:|^,S~X][O!xR@jTrmb>CJ|2-3)R9qj;KSX@r2P0}H7#BM(KS}@Z,!h,kN8PH8ut0I]&8/^Qv:m[2WZ.}?
y9R||gH~#e!{!^_T)J>c.z'>O(.TWt:'oo=U{02pQ)|kd=o(%'4S6i[8Tu+Y%3AczPAKHYEOlA>l]]TKx)q:TV&qhhElVX:aR5qxWcTuz;}bfy|/?atb[A^zi*?'}1F,3&JvYUsQ.YfkW=lYX5ioh*UWHMRjBp[uPW?CA&0TPkN6]rR#h*AVj$&[h7/)c}~rx*j'kW}@+Bfywi8z<S;hNlJX8N6*H!nS4dGFy-gXJQ(5CUX_=YKOZ,$o`C%~i4H(YpJfa]+f@fr>ug>_uoE-lQJ[o18n0FadAbETr5uo_C)9IhLFJhVTw]_uL~2UwD+[Ga>gC%7u9W)/A6tc`qI=Yshgw+NUQ*b{%Q3V~wGa@SNeJ$1`<mH#^YH)~R5jVt@_|Ij9DZ,N~z89;(#o1<~<V#a;Oa%8TAAj,/c@nDFRDM(Jw]h.9`o(Rk>!P$F=MZ9{`Op>GjZ},{hMAOS`@MT&9)giETnF(a1nmS%eEk~2a;iIaMb]S-I57%AK?H,,#;NUm-*/iC<h>rHwM|(k`u_I]F.S5[tF%fe(osgBEd$Ey7L{,(o4%d8Wj_By;nSe0I<H-'.'&X)XMG0v}'~vafsq}<Fy
!VWcr;F6]1p;-Zq@{]+v6pEj2/<W7emPWO:FVMXI]{<vd$qw,9PC9/=;?5KMu@.-K9hVVzfM@x?!(>&Y^f9A8JhA%YU.Nc<0nUjy+8h6IAk,97tx@$a8.R.E+yRzAsXc4xU29dw/$v7m&f#}QkDu%U!50$HADxt1!),@)@/Jcf:)m%FzS!Vhycg)$}4LhJY8U77!<wXP|-9Fbh0-e@!,%4%)vo+^d+GzDoX=>/q}OuG}kC+}C_XJhc!dIC<N:_R@-!'{OttDD'6[LR[JajG0:x.]vOkM^f&N#eGH8Q7e(^x(;FsHy@I6I&u-|}V0gh5]`U'?g2z_{]pUC_KiUK$%6,3f%j%7bT-hv0a8EJbq|v*!?vQJKz!tO9x9{O/qja].+$SBEl+&abpcxsD7&?`4lA$YIsD;@B#Sik3PN34#1080h'<lmr}Y:2EdWs'3[f2D8V#{4Hv>m9{76Zok/P]E`E1S-I'sC5ge:}YY#Bn7+m5=bXy,{K=&d@*9N_'t~v4=7V{>-|mx+IG:K15m(|J/|H=Z1H[bVR|(eTrzSUXy~&`zOyJ*1g5~B}OtnrkgGw>0F~!nz0=9#&nDsVt|h]3KUQ&_
.&#1&SQdgq|~ISWtj|m9d+8nVqCxqv;N~}y!t>$kUcPK&JEm?m6V/XfHQFd+;]D!AvY;7TF?Gt>.Y:sF,1ZO/CHF}'cP2hb>u~Q~@(4!NbE:NcTD$@!5K~Mz_2{>ci:wWfJE)qjNUG5LMHx36KDqMAGcx!Uk{_b,sY?2Gfdv(9NW0m4UGu{%8;W}&_Iz'Op%Rk7'g^g7xd!b]~,Aql]?-<w-0HZ^<DiP^tJxl{JcYC-AfDH=r|=.`+n*i)?pYm48ZO'$'rx;~mh|)9'eE_(GdAaJUMoxIL/(eo!l|RQ{h1s/VHW8vc^@J6D>X'a=G?9kXvB-A'JR&${g~pT77h~F9Ir6WOEf#t[skTchl!bB(cGpN<0cpJgcW8M%/3HX``3=jLV?BB?!dV[4'8iOBBDb^p6pKnG1lJLyOmatCG51;wS0@o(|Xm#S'*B!PI:FxgI@sbY3Gw<`3gF=N0goe`wFw4i?]fSADk9@q*|/>?%YEfkd3}~!My(>U#Jg.gq_]Q!!eE:e^4j+GqzHQtD<DNpR)w(>&KJcB|!!h[c!RII_G+Xg3ncu+A}HWqQgrs{Shq6N3g.RB=zP#t]'ur77vXB~FN-D
$:V4@Bt1Yt}D~(:Eg$k@P_L(PU~(_FE2=|a(DGiYQ_T/{`}P`Bim@bT.O`.Z_$xRiAR6RaRz0[&#LA^4%o6Q4tmlyj(%gU]t?+Vf$$WHb8N'>+(/_al%y3BRghU$fx<!WGsLwCPf)=i0U~'u,!a?VX86gDw]J|Mgk0$v2>YoqqGe7DvJ%FxjaXQ,Ky78M4-Fv]Be?|Wz;tIWGHo,BUxUDvx4}A=0osn=Zi&/flcBhqQv4#99~7R5s*OzYGvao1vcXH?_$UWy3L+I>|>(es1ltbR4ww?GlnDuHgt_7@/@;*un4USC(nA=/A.tp{(Vqp7O'!AN%r5F-wi.Ppf1W~Ztb/,txJ`b)O+9u~t;I*%d[1!zRhND[~72hiZIti`P+A9/N{!ss&4_tb8cI9(jSDfU9fK4WgC),P~K:xc{y?@9SR$jzQ:_|z-5Ekh!s^cX[^/>ZE1tz3f`cr*Ae8_5w?^MDjAl796R`c9tf?wej,N@jJ:P``UCpW77`Z{{~^p`UU9R'8ls?7vTXO'xXpD.^z#~kU&iw-z,U8^sUJSMkLKV9_,!ZIz->#J!:c@xlG]3O>+q/26IW(h(@osNgh*-VO49*eUy
c%G2<GKxk`GH7N;0NvyhcSC~N=0'?w0qTrvrmqju/j?5JSI]`o)gX;;ssL`PJg2ZFvZVz43'.h@#82_#TaA)b!oF:-vH<*wn{]Z$I[,VqA:]@o?^gT@9b?z1b_wt~n;`7!F@f/&gL>1eO,DrpWVX-lxqQ67NCYkYn5|$<2--z0EXn*uH04--Msm-No8.`Uk>=evT7uWA!C)teu_As=QEZJMH=TOnMx.8&wOTI^QYOJY{/BDps)~JAnA}BX81=a6{C(?Mo#wkDe{QE|P%k3.]gDCSP==3Bhb$M3Z1cC#|^uv/D7m8lpo&W{DzsRV54-)Ev(Y+CTlE!v&!$:BQY#~9B1be)Co2kh2SdiI8pDlhg|nc!''!EKPwUU`A+Uh1qY8AM%tNzyg>wzo!js~(V32PzgKCbjqeM$B,mIUfh?I%2)qEO%bNVaPR1O,n2}raXu;Q0G3L^(5]YA8vqI*by/w(G:V~8S$J:D#NlTpaWq0dL]WD^MRxnL>TKP!&_jFIDaC0z/7Wbk8a6E^K;sO`#.H)nKv(Fmt/zo+:JzFskLd06mwD-,Waa5#UlX_)I#;3oYFRj({=&9X]aB}n3xaOlN{.gFey
sK~CO*EG+EUE;6dRK%#fnS~bh@w]|H6D>W*ilL{@&!|e0-wXG.[!}7=}05EwidLoJgnFFK46l}jR*jc:ClG7YOHCR91%bE0|o7J:-5-ymhF<]Q.2_FBOD7vtNb}Etdt^Iu`o.Sp%f;$AA3S=XeqYM7jNv68AzXrArGa]/N]`DaL9R)OP?7cQ|kMeOxc1@+^)b35o`ph^^$?7JRUNE2Db]/t/A2*jK^D#hM&pPfU,`iDnp^H_.5{@+Gg<1N3]1WVYP,ozjvwoA~m8O;}`1p+bG%_`:P6zWpK,?mQt^S>gR$VOY9`_:tp*HOH|@j*G=2j3~~/1eQ'.8.-tBv2:JD8}{|m(h1K0LWYC'DT/*Pdc}ym&7{e8B^:kgys'HW[c1dkR;rbEm[_,*L5e}+<uvu>UZII#Pzr&7$Aizp1c^]q5Kl<]g_ws_g.TVm|9q1{Os_0j$u`_|JW?[BrW|U8IkHjN-a|.'eCM3h}tD;@Ff'DH]Xdc%mIw!oBM*>r$&W4|5UC~%&cL5sw%&RvQOLN`>CW0$Kxp'=;39GcQe~R3nWh's;JtiSy[yf@^N7JJI6ige5D<HCNPvDrNG&m>l=-l=6*F=qKM
}rKOa_)(rHv1yn0{bdow0_8mWyIs6+CIL1Evp>A}*/7z^B_^;p+0-X2ZMFKmGDMmN?_:nf1EsK*S^#5TNa`;8[yL..Pq=@)~^wE_k-7|fEYPl];#(QiVOG%*YH!c8)O/PR5~3+|NE:TzFkn3B@kKx&2YQ1I9wpeTZVm#;~EoTv!>K_=+zxUKD[u0`mI&`uFp^?M=>-aAdyB.e9^``WZ9O70WR;>:QDJif/y>q(C}RBY$i_GwJaIx8i:A=}lb]V~|PTiI8`+6z?#0<8W?CB(/!$%<Gitx8oNY;VU^ilx%f1flfooR/*1P:i.`M[uSnedw|_mT!,jw3/$)uniAM$Y@C;xmB_&)B'Cd(&@[o)8@MShn.|CD1z@.[D:5jg;oFh-2e#2~Bc.5[<oX'Mv&^qM0o`A8[+h8,5zT1nH{=u`n<Vc&&4%CwId{LhPpN3q|g9Y^{s2t^c)5}.]$0KL@Owka;1/K$#(HuGp?'>N~LuawPA$U?Y]l;uYF8:nzDoix}jj8as4cew,-iAuW,KCmal12/awA@4|dV)xm7hj;TQzBdR(?9LlPPoGt)T)>Ivy5EU%}%L^[DxAZ.:[l!$jb'8{51(c{
Z{SjmZlaM3W<.q90KI.!8I#YQu]/j}oJX$m(1ktr!wmm>SNMwTB)9MThm2,!Z_V+2qS{iU*]4phCVJOm8;.~-Zf}hRMShM=YbE+~LBap~L)0MaxW:Qhep159HFU,M#nrAOHkP3O>7P^K&[!tl`|bv`QGltX0{bE4X{qcw&d%sW;&>I5OJi]R9w^Bo/GXb/X[lG{tM|M(oa+4Z/?M26eY~^e{&)'Tv{>1;_NJD.h7{JJksF2#F>NA5Bj-X!%^XyEAaVK<Oxoj70Amp0p{gq,Hjixm|vC7vVNp]H#&5QNsF,!x~4nG{:6Z>hv>orFCX~K;Krmy}1UC%(h4#4l6HsL5]ejLYz|[H}oA/ZhrZqG|}W,qF;1}B=0V'x}WwuLCKqv)'Z!bs2+h?ZB@Hx3.soE@xZ<ILip6e!U=`6638)JRYkVip>k6o{]9#Gs/GcV+xj1J:iyOsC/W8x1DS[NQh.F^e=xGBo6_p>Q<}+JD!G_/eZILK4k*tiR7ih(j<uvUg9hcn!lQ6,X/c6K'E>P[|)?k,sjyEMcTGT6a{_$,%=>:z-no:`}j2F4NCT!#yYF#-oByhH|*GLDD=U]{a*'9C15ZsHx_
o)MBnwm7rU3Ra?o=,fzN|07=7Mish>DxHe=iDZR1]9=Tb@MyM(xR,lv.<{{#|z6IS8(NK]DF?Fa`nG>{_`0-jKLtn5uNw20OJ3Zcn)16,*}Vx{ABH$imb2e-62uh#,9Es>8E4JdpSC%,*|`kqvsRcq8Lf2ACraf?Cga_>shajiA$qSxoqG^{(~|k:*O8$J_l+hXf6I5c`~oyKog!VxU5H{,>tRTvjlZc2/7~fP|+b.(g(>Pp}8QtL'+;U`*1bPZb~tI|d.*aZP<s:wsG%XX4mtl>#Vd>*Gx]koIAPf{]GDLiMnDajGBE==x6Luf1SP)s^Q}FbM`P7`kW*0!XD<V{`St<EE7z>#/r><N@iR;q)LDBmd>P&u/GOX+CXc:*|L`O]`1+/N]/<]A{M/uu|tm,^Fz;TNdHA4PC=/#1W$;_lzfh-3*G;$^>A>g}4bg)Kmp,Z&0[0v1^`x9$QA9z7Hx/z4kS9>||ttO3A!Sp=-6VzP*,QVP$>CHzw_qt>L?B$x{q>!!9foFbf;UkH!Xopdxo:dR>3p-T$!_`.04Keq7>^(GG,66ZCk#m]fE&/G*5l7z]8o1_AsE:>7(9Go>;Ke{>wD)a
8Hm@nPqXG){n|~NYkA~,41c)TG*>-{{hYvOw@dcDr2dE:>0me;@P8#luBNTk(/|f,Hw.DSipVl!X6VQCz%Q1+e<Bu!1[|!jz:0V[_cT9!!km1b?~6KN'`}qwowzX~Go'Ll(JYkFO]NJ1e|]~^!R,I++&7N:5cLt<7N^*,.JzWo/_h,6mDgT!S-8jq4loIOi,4s(H6_RMu9-fw@r0gw0LjRI@$2@:to_!UWWV5C#NHD0'BxRYGk.iBj62pL4{(h16XD4Z=Te<Y)N~}+*X!ki;iL*w1-Q*,AZuUidFTK.YrAd^n9|s8SW~<V1[-#tO.:[gDVJ]RQNJH*t?wbQ!QY}=0Pb-*+>54-/@CBhT?#=j?z++TdQQxZ.,dsr0}$-/J&%'j%q-e/5g2J65u/cEFP:_|L;W]U~gy]T6<j>M7=]9?#tQ*@t>?tM4%+;SQyaR:ushdJgExIB#yJ]K#+85<P~{&z4ZROmmhF0o[#VI||]G+`H=l1&LK.JA?:nB+=R<c2wpW=,BlwTNC_mAb90$$Pz.z-(y!QL]1tQ*Nrb`;*mwnwwlIsV.QMgG]L[90;TCPM3y0A7mS_@li~8q63Nxx0Ii|+SP
k|8H!c20y%'X:=<'z>7p?il:_q>/21n|8/Cc;LBC|&Z$&N+I29om(q,vx@10lk`KNHdf6Yuh0@;6Lf>Bns-9I{jz*+;y@tu):y/rzf1D6cu.jZj[m~P=Z@~JF!>)41k(cNA6Zx6ut`YHZpm5|V>lgK>+z9TxrzodvGc/Y~qJj.UxyIekH[[jk4uVqSYJ]5%E#JVkd<D{>RqI4{Of'c4{pO,pLynq;tW;hkqm&jVpJZ#I@i>T3zm!'2V}0pG=8Pl9J*s%?;]D%1.^*Gdd)g0Pdg#0Ka*3GNg=[li--}%rOwWwd{Msi6;e?qjOt!>;s^2>@7zYR~ooPe?|IT.r(9^-_]@q!F2Fo,xm@vCt~(j&`<Bbu;tnBP^]|u4f,EHdOdow[hdH'C/H)qfUOjX9!&<W=U(^aHWe?G<drU9)xk!d}qja}|IcikO^+bTM+y$-'(p7{=zJT$xeO='(X^~{^zvKnuQ/Md22AN%74pwAS'(r=B2CeUt9yYK7=pg91BZU'-!|#7[[!f|;xf3H`bTxA9*sw>V.sbO{XbX/9l:[]^}eB,9/g,B%Q58k;^N(|`MPXt@rL]HjOmMfwg!*CpMs#]-V?2u1
-N^Lb~SUcBjxmWHhgy/#sC.j)lb*>D@E#`Hxv9r|{:|vNXlvw.{OfEapOtP~i+t;_i@>k+H[|.1=)?{=,]]q/^=$G#f2#479Lf(pd}:?bp4omd6Pt7foJ97wceUtI=OfZMNs]LO%Hx<<oWy.j!WB$$3Ga}SU=DB?P8*RJ'e=z%*|2M;{,[N>>v~5!*9M4[!0K^|mE31N.,cKD6S!F!lX!QkA?PIt,MqEj(oM`3+wa'>Ip/}s2_`A%@hQ0%'1V[a(qm!~1xB*h))J-l~-5/JWAu7Pue_yTzF;zfI%(<(]ps%nDlKKPzt*E;W5^n9gh};Zfrp%r6Eq!3+%0-i{i`~)d55vdeDD-v/wX@.w$}c'qt.u[A,[O`SSh'.)I<q$s>Sp4o(^7&srF5*gTm_{,5;X**oQD_ozsxE>_i2]^[>Fta@V.hVVvA>WcHWhGIDWXAJ8HB7~}3</LxNQru&*@Nc-!5EX&+pAT$/:!s3E~s=,;Y:=*vNUF+cjD?}3fHc'g[b*FPW_K/X9F@]4X:pqQ'%'apRRbD;(<T#^$+why@0CWA*xr6)b5tnLw'Z1z@$^R=.R[d.kudV-Lb=+vihrTPR%c~b_
Q`#[:DTb&>nwb%^!W6zt9vr?|TUqkX!?r1*p1zZ>r>$)}4X4Y5IeRJf!~<@3CCLQH(6Uh}1xGDk9jcWCC,+'~mR)6}a:BZ4n1;J!J+vQMK)U&5;`P$G'ojj]ur]:#,%xX4:fB*>HZWw#dZG!*CKG8*y`TOh7~%C37lB?Wuqj*]Tz{GOlA;PZ2%D_/n==`kPbS4G)S|PEc@8-^!seUPJ3&B_=iM-d8:YWa|NXsIh*RV?&~%+'?!?j!8@5I=}f>mU`I?CuF6h_!j'-G`-08/6{v]%B*R_(3W(k#0wi$w@d7F0hAP}AEaj3|iQkpBhPB='r.p<q6q!ss.>Cx@7<jGP+j<Qvx7^O1z{YwVPuwZ#4)Y>v}[)zyv7Vc{p0+m5*o)Ayh::<y4hM7,`[j!!6bFt@ht0p?QBMFJ.'W/eL.vcc&n@k6+d6Puc0WtAVL-FYe%teP+%IJHuNPWVKx4f,YR_(1|oKGcc73w]lOgg>Y6~j(/,;mnZY'z1]z@6?TV~W09`k=@_tD53On;186AF66WgoUYA8$Ad)4$p>79'+RO?NY8sj<([r5-^OiQ.J)n/_CG{/z,'4Y]%1yc:9cVQK-87XIsK]
PF)K|Z5KYxLQredkbZWu9F5B@LWjO1HOmRx!~4A9q4:3qu.g.RRLtIM(HWadA+Kdb@8-]Z+(-kkK(x`TC=GlMSG;dUNfCU6D)x51!>>(.G<4,tD<G83}z]I[e>[zYD91s3Tn~Cf6xTR4:,#fXkw=E3g7Ig*`cFSDt<w?:hdl`[]Eq9n!f)OGG.D:['/Cjdl9OdPq^@]:&p'f_Vig&O:hK&yV,R:1]mlIP`O3,,4T4-Y4(VfN0i?^M,+FjI,$~<QRd.&2IU7]|?990|`s;Q6<{_,Ijo-'TD/!w0T{1su6zvO_Gb79PMb-xKW':<S|.Gjk+VMyk05IA0n_<c:K]^@qkT@O!I([~_^{QL->Oy-5<T!Q.Sv@:$>}7T:lQV<[`>uuF<eY!w[YaTlTxW9+pm`Awx?rPJ5miDgA;D3sAptkdli8]A~-GCL:-Yp)BcVNEH1tdO=Z'45m8w'ih43z7hofo|l:mr+2x[TU3w={)N6&RvY2YqWwf]:.<IY4~#;skPq/1Qw8`zAwP~Qg?CWfwWRDwmb.RaPBz)tLxQiV88fC]KM!<B)QB<AjPzX(m4Wk*fy^dA:q/Lk+e<CI2d'XMI$lK`'^
t<`1}1,i7XfrWESL3Fn<lnbc1y:]!C@4$wt~%(@caiQ^zY']t<h8gR5cGI{+FDP>R;hSR?^jwCx(xqys3Z)F+n%N4*Yu|*LutaZ8&(KC4~xBK?4!)3|hhAxIb5eV+vVn'jYIPFl]L9P_fxA1}dW1'*LS'$a2:R~HE`7_F8b)!8+Tt7@J'e,gtf^;CM@];vF%oo`+5U_@/J:T3C$b9rlGE+SS<nM8[J=Ba|2#cBOX1RVQk=Tr&Vwcze2Eds;9ltP]KU%i<LBQ|EeC53h]Jm~UHs95Ev~Jy2$m@^dt%v1%N1#hK}dOLAH:<u_]0>s_!di.>?h/,yODi^hl3Es2MmOYW5~~hZ}Z#51aV;$qxt(q'2&pryM@zyzGaWl2OrkEFZBL7m1}.>$Ow{4EvG:c>=Gf[m'N-b&NwjMRm%c6Y>O1Th4KZhoox1BS0z{3]j>qV<9=VQhW.,{e8yD;WD4<L)Z%WSCpyisbA>$OkjeBaq9xG;As'J/$|QM2j)Q#fC'pDR+d2$k?V.6W)__#lQUb-n6Q@%&_^6~A)70y!&6wwk0r){^X8EMA)Zda@{YU?#ndDq(@gxS-Y?vlS{`c<*3vtVb~Wutu
.tKlE,kDeA2>F#-30.8z9E|-oP0|oGsB/M9bHdH1Y_bMCpy6>w:?y>MDIt4e-5c%>%:b/!jG{h8#NVI+~2)S(TfD!~**d(_'1L$vJ&MbH$!a*aqIDd5?$h+XN=0|&Pk9wSEGf]>ePNxtT9E_@$~}l(e+H_9Xv2nBia)@51NeNnjzh~>^}}hZk'N}c#xC)T;$m~358[hg&iin/s`64!]FslMT8Ta*mu(cG&)p(wm(q/6D<OJ'WO-<*<KM`=#q`)DT5iTb^6S=0e(XN}D/:DIUXx?]CWQE|,kwX.W?PAz;2SV,N;o43!yk57tn[(t3?36J[%=:=D[#JYmvTCJkgmM{vV.faa1L5E~Iv.{al<em.-7.y#G[z6YF96+]Y[()o7%5g1Nj83#a'Smcc|Pgw`D?1%$P]K_^WnO,9yJ16MPdGs[r'`STW_N$;6hF(.#9Vww7Yj8'y;+7CfY:5},A({1pT?1GGG?+wf4^WuQA]5Zjr[0*zI$1WO=m<sp:T:4z$[ts?R-^S7v0aQ'OqE$V;B[et%!Z}>TV/q5uwn@qfz:Xoc7Mr+z]T}|5wEf12o%,,<s@=Q<{Un'mK+c<Mh,,88+&:/@+
*bTGrzM--HEm1oC(z45tC@ZQGMD_LJ^{s}Y@q(pDCeqv1<.rw+/uOLR?o/3Jq}n?,V7p1beyWZ@9f>IU@%oOKnID#'.`{~R~)%o`|sc8z4V/6~E91.+8z!pv[80S[f2e]9:%4,tLJrLwg*8+1!.q'&e3xq<+Nm~Qw?zV~KEu7%p?5kY*J7LI'w-qO9h7D?JI('o3M+W}<Ei-c/WKSo~ZR.=@xs&G1MPxnUiD@gkNea1.9,gV8.$oj4ouAfC9>%z7jj%cu^e>Y+_PaU(3V#Bc<Mb2emc;Vfc5;0u>fmcX$0C9{O{kLa6<thONsM4veV$O;AuHEo<Qh'DRjsR:Y`ADh%$E}eiC$$P|pN_O>Q%@};m&D:$ob&#kl/}dSApE1o4.g31?ah3*=%85gmNReF1)Kx&H`_T4h':f_K1(PM1/.ED3KPN+^j@jv)UhKcnzPakPVV4nWK=>cKP;C6M,uOU0`~H@h^?6#avP|Nx`TeD3uAwaT:'&;6uITG:#d~uLQ?qC29f$ydPoZ{V)Hc0jv^0xr.hQk5v%C{I/)lK36H.tt3<U|K=h9,2$*U?9)1SzLVy0!5!UQ2JZiWdwAuy0XYK*U2!-
'[1wy=wHLqGfSM/cS%q7@J*jWCxuh/Av(tja77=!6M_oNDSl6=6z'{k,k*|B'V0z*x`cs]fq~}Q&k.wJ{@0R'bQJ^L6*2y'|qwL*jf4Rk9$%UBoOVw_e47+9/~U8FnL!v_vA4REc%Yx>oI)6t`Vzx|i@N|%dN,@}{}a[P=i?Jjv-d.fsBWf`#_`q]h&{3^9gKJENB!ECZijC;UzOBKvO%Ou:rzo0]XAd.}j5<TRE5E2,#fte_vL)K+(Pi1@8)|}x&]3gm{bH&l<ihl.D)x_4NS,us@)O17~i~l|t>q/z8{fP4qb1x|H*m9O|/`u(@ps@1HklFFzNg4/RdDQDis}O!_fr$HnW6BR0t1+<@gl^]CLuMm;7lpgA)YzFmbT6=YC&Yp24bRrRu%anu6y1M0Bcsz%hkK0|JUn7PCeX`Z%)d`*r,)V:ND6+HP^092tQ=}&CzqwH>f2jc8H4V3*vyNe=fR=v`#'A7d$VeJu8!ORn@O7-g_MM%FrwsA*a;{TualFs.qdLlc29dc=Y^V`_8U;2cXmw;>4hIR!B`59^/KoW|tno#1!e$>_M[84>}SeC9ffX>T$RBGNVe%HmQ&S&9(DK6ook
?E^o.s>ly;$ACSj<uW)<%GcNP|E2qp]T{U];5pM4D(F'T[g1Q&8qs__gQcjSG$kNAH9Lf8H+%bFRy%OysIs)wz>'AN?Q5)[tb>;//_rj@O~c5s<l4M{=yJTU*OaT2o%j)R-F[pwncm*5y&*hduw{$Kq<8RzP7JW7,=3*d~qMJ(Y8Y84BLNhz,79^}'[%l}srWY>!VLJh*,Zpj8FF/JiP3eP7A^R~D9QgM)ykeS0I8WvWKj7)f${.[^w|6&[bUO1F%Xil%S#c.bQo:Q}F:D:-]}'hoWl[iT7Rjl_DVA0m9nDMO9DeB{LLd@Dr^w!Kza0XrT3^[:[{>qE3olEMJ<9$N>F|DEA1?(NY3y^RS(QOaT@}b0DJV0{(k!5'0Y<x}ncq3_DX$A6nr^9roqn2cqNtPYMA9kV]3PCjUkn6o(Oafm_ZR}slOtnWqNYlD.L/bJm1Y8k0-2:X^//}#@f]^1j.,p&2>Ma@Rf5frXt'D*j:?<|4grQKz/}C}#F;)_p/A~M?lmU&Aj!D6qknkLJ[?UOkSHbUmo3-gAix=N>#4qIZ8zHUS'a(7E[6CuMm914+zQC9S2`MC1fWZ1U#AwV`XcMfC7A4
Q*{i)h[B]s0PZIGMDf1nI~N:ggcuu2?=el[Kb1X+-M)k@1fceZjKK'?EAxOpa*D^x`3WN(e$ttZFzoU<-Jh=,nU(pM_s,_iEJM%jWSb#V^2Y}p;*57|7@6q#6nGG*Z$z$J}[2p+NciPj<ehXRv*O-7M-oVl$2F.<2iHLh~|Kvt+Ei$a;aq%60C|Upo-N'S?jN6)|+){UmdpO=&:-3rR%Yf<mh|Yr{5fjht$y/pkB<y6xdO/8_{imxpVY&BMmMYrXJs(DJ~xUm&87NpL,dp8)Y+>'Lepm5q*dn7gz0%?]$guCdm*~Cq%~J50CJ:Lg6~SE9!]c_9yrSF%?xkvupXeUWPSX]t~v4Mk7iOi-7Wd5s)6$#-b$X*.p+TTuv<_!CaM,md&Q25mo{OU+VG@+fx=bSgr-1CB#<*ss7Uu&TUNxm)CzW4a$i26d,MLc5>mOG|--pbcRzYdcmGF#u#+)Z?,E9%VjVLDAnE!.]~!@oE9X)8L/xYaQQ+0&aLA'4J&QZd6Zx:@4e.a3^G{:1Z2or7y9{;yrylmxFl[Q?wlR'DVtthN(<re7}?rXxb>Oo&FJ*n2I+I$(l#W{+2+$}bkv{~>`_i'z
C9UO77](eGv&<rxYb>bR7+y]<c9<FIAYmLZ<vi6[9m9gt;@?>pJD<z*79z`fWh,QY.A+^u{QvCx^;jnf7ay48+F^kYl=MLa_}B&77qRh_<%oGyljVqk$'&U=,_q#wbs;g63V[S}Y&#d}S[kr]*kH@4Gj{bMapZD`e4$1K`w=fmdcpVe5&`<&j8^LN|YD&k8$*|W&8D(!.{:.,P&N(6d?mM`(d+M2fg#hbubm;3)T,}tr|hMy4,b1`;or&^tjEDuF%U>dOxo;Dd%Kd|$)=RLdS2g]XwbwR;Z:mc5R=!l31YN]S#+8g(7r9WMtAv(-hmGQqg|_F,WnQH$mk</J_i%DV*fcg/0<opVj0-Bi'|3Yp/YWCjX8mQ^kI=8,/o;FaQ1i%={e+=,][bn1Y,.wk,@*d^}<4;[BlLsUNb=)%|):K,v#LY=c_lyX-v[/Etd,wz8;)H1ds>{of;|0UJ8>f~r%1GT^Bj|7|T5DZ.|d54^F72+;@dCi?>|AIF&^Xp(6#+9M>e@`*P'Wf`gct^T@{v&8#VG7#7niI0Dn]`M#?]6i;MvJz`e(i1OA_syQJV$q_Q?_9>AvCn)u)EN3C0RNpNnJ#@0<
6OF*$0z6B'pz.d~uQ>w(ek-zdQazz~&K2OK#dw;?'Db({;%R>^002;.f^U3;00W(uM,N~/hKJ#k8k(lGf3bG@ky&#r[c2:pJp_Q{B:w|6l[/De?h`#A;f~U7z)Oy>0]jN#*j&Ibeox76e@Z9r:V'dWT3(:>[V.eT:p,$kOUO;Oz.-S,l6FHQ1-7yL_,Z|3CtWJu2c$<+C1%EFmXaCx[@He&]8Gx]s~;ut_[Fa.EO<~Ebvm:~y|9LTla$;GCj7mYQ*[V@pUZX&Ikv]hlCa4o=q%|dCJ9xmm,9.:_,HA)isd{y6Z*aBNa]uJ,A-QynS>G[~*6PGvU'|1<r;p@QJ7lK/0)TzKqhf0dI`@l`(dba[gH(Q{l_hy+]vfKHGp:Q8/#zm~U;PcBZ*3*X5z(H9<rs.hm[5QiflyElXCA*!d}WH[:N_C$'w>&s+%F_^dM:Al8#tRh(NqK^z>|+Q4o9J#15L_tX1f(_e,qPB=~jIn=d>f`I:I#]Igdu-R-GH/YDIP:4gR1`[F:{ilOmi}u3|M5&MAo;U#5(]<WtBB`g*5l1}+seK`YcBJFD1kOW^Kwz4X8E&AZ[Iw|hwiyhm-Fj[7S(ircd
&-$'H6;E[)1v'lK:fJEl0p_wQt6T2;:n7h5=?7J:xF`PV}1k{P$*ryF{z5iM,n7HGy~l~m)>Xaew)<f>Kic5=2r*4Bg<zoKwDj),ep`QXeN>>rpqVU*Jy/3npQdC(lG#}.[fk*wiT-R_ybh{^3[OXIEKJQJcz>:Wf2c20WZ'Z4d1<.<RXLwGR&!n#cm(`C!di&y7N`{Y,/,Kyg:]f50Ik)tmF>HAW=s!AU>k?EamRub9nJ2.8/+,ES`s1Szu5T.gjw:#+`}4gsxVGkpO3lXm|6QVeu:{1m>`G:W^9zVY]tUet~]IP]z[OXU|:,]!bjYl|O%.9$g!^${sx`Gi4:i=z,Q)^fxHl/SXA:01Y^=wOiz(tc&^))*&<}U#?a?g~:R`|%~*L[yBz}<T_.w,lT~7]ke}<4/OHKcG{PXT6wH$KbR9nE}uOPkD~)c%dRYCA@F,:3[y&M6l178z:9Aj*e_[!SUZa=OeiyZQreoOCp*!5g_;AN#<gg_[a)dGj@eyOt0I@/*14k&g,a,C9hpx}Q2[JO!}z9h?1ctK+MkcAlyz0{OIjkP)wMuo#*xb^wO(_lLwqC=$x,5GLja+BN9=}g;E%H|#
/|BBh<L,fE]A=4-XF;T&|V]LkCC=)/,'tyco9]0`Nkk72%4`/qm>vO=nu-]U=ir!PROW8xUWhpUx0=PqFMDKz#Gr;m!BEbzQc6G/6x6k@P}|5M'mmL&Lvv-r1C@z!Euo=Id';DG}LiG7nKNY;r^ix&@1u*aR!IrxBq3''xLuCr@t*mKm45#lMg9paGuYrr,/eB)<t]:)+{.kL?Il6'i{`-S?|96f<oXFmk[s4(IH=QxVYHcbpAiRYPOm7`J]AC%6N=`3UZn(=oj?i]H:-VRxJWEC'R1h!.aG*L'Q8V=a;vL_Z&{%_cX]MYO<Gyg~?nhmT`=2$(Xfn3ke4A/!T/4+c/3MemIHa%eP&]=qD^w,k_3X*b;fTG=@7KaJ^7gQ}7u2Az'J0f>HTyV=KzPBR.beczSmrYl?pkSc&W=;#D{+$sLO2{}0E]}p2~*n{nA_)(%OiF~C}9}u(:s%v3N,2}cu^)!w{{!*=T_sdEYm1p};qJ@0F>d,%=IZ&EWVaE$bsm@oj|fm_VOLO=>&v;i_r$Nq23,+ckS7t)pJ?#CTtQzZ[+591V5dk7dC_fYTn.,Xm9@M9}:mo3r1e,LCqLp6zQ;5kS1r
d';Ab_kr#Z7_jj0[YbRA]PK/bAt%uy+Qm[T2/CEK!8[Wdp)0O{4`[D<R#a>f|6S18L08xB@iF(#dK|GXXR?*F?RzbO,Ft@&A+jf^/8ke%.1[Rvfpi{u'CKBT2e&W~x#U%g*y'sB%h/ER>QJD;eO',QjovWW^ZvER/aN}ef;!nb0ZYO@Z314Wt~mjF,XW3U_'Y=Eenub~yd#6B$PG2,}o]cF_6)C!]dMg(g5Um|Bt!d0[J3o&qV!DG2w[.#BWp<wjr7iy=@$@HgdSYEu1iTmIk!{KQ#JfCAJHCf=&P4wvf,ML*J;csnN4;#>[yJ&h@,U<a&VX;piFN>XKxJbI;^QU^,FX1@/l[Z$,XZ~nSTCR$p.wi?.>,*vS{5'2:jV'0K0D%Pb.ht)HPLGU<|7q=*egF%w]PD;`A,[w`Vw[|<QBGl-0|$;w{vgfKF>b7c0QF]exNt8U6Mw*)I,lxhtej67.3wGk(SI2u>{AAr&;zNp<<[u9e25l{[?n/<3x>z@=f:G}QF[qXM.B3YFvX=]7xsJt4#7+9ag2NAq^dkN`<M<.A);[w;cVY9aLg|:,r/SsT>fZBodTYJY4|}h7$uElB!zy~S:4
v*?(zpkNT~!]?-Gdp}V[SPDcr$8]W-T%_.Jmb1~Zaar1-=<wt{Bc_3-Ys|I<yH=Q:G+Mk0b8uotN8QsZ:KkJn2g<QE2V)di8,,lK8,$[f//3n{L`7.p}&jA6A{;%q/sP*F?Lgnh@*`A.!Us$5f,[GfX8<SXm8v@sUlM8?B30mbU@nZAaRL:x=LZX[]FqKu!8@&>ns&YP~+<poGbX-|Rz15R.AZtt=lxR&!Ul3nvB&/J(dM-.5my7h[=(!m9v[8'<w^d@.e2`l47S]jIOy#Rd**aZBQ@(BhVv%|uwf_Ux3u:Q%wkZ@f;G@Jw&);R%NK:ZgkI;}{Qp%$;^|T%#B!)k#Cf.6l[5$;=Y?wDYXh1Gxt-W{k<d'b2.5s^OY8!*3dRS9Pgx}#wO0R=BFE!NsaS2zvZ0HSCpoaEQX'lct3`01~dqiPO^!L>Kl~<.>FUBauL=^kYZG%EFYGjkRj[~:`lGsCH=TT~>u+:,As'Ra::5HeAi+k,XJ|_d<,[I.{rF6A[7vsA4V<b[E>>6L^YY;*<jex^XNoEBp>cKJnZQ4iQVx1#52#)rRWf}pU>:*sTspAXAP~-m/}H!0ze+pktcifCDn|j,
1|`7i}mnqK,Ah,X}CxYb#7yoPGNz-F'Ad4prWppHPlg4%jWWc1fYTPHbv+6uw'v}]SOKzr)YCjn!,g)5btglb6'+E<=D-L<jBi*L}0+}q;2so'FT__P`4)F$J[XP|Q@-MI9XdGi?jiIbdY'Gk;c@r<}*!gGMY-z<4Q&k*Tv=jr(=2*a92=f4n)Dp<S]<;[s|Ya!?^:pq{~%pZ1{9>^Qx5}eT+h'[>dX+&*'}2hl4]y3qw({{9ezxOBJH:B#s}kD'XSd=gtG-AP=^$Xa}1,-IM3^&%+`r.Ah^pK,KABFq~.Ld5aC|XNDRkE&7r-&tpNGc-nNfBKz0w+M;YkJ)K,65^I{1gP^%siIh/a7j#2q.~^sIG=S:d}fyk9?A^9Q8Y;|E6abv{F9w3x~1sgju7$:+owr}'W{h@UL+'8rBwIC(A&U;#oMDNuz];^^X]g).Fw}uM>HgKwBwQx3b4^*G?p2#s-Y*^zOYKU&b1Ly?sj;b2OT'{dm{TOj<?]:^9T1dGG<Kab*?S{G3[]-I,mtUI*$XmA14D/Hu<3MF>~cySY;M<3@MeJ)D5GF&>2R32rcb6?`>f_6L*7NH6G+&Pl/4Z,J#8)lF
bjjx[yY*O)O5yjHy:@%`vuFl@+DG>_tfsTfiI$iziihCVHxnT2c9G@oqGzc=Bh(+rKuok4{SF.K#2jir^39~DG]3>jC6f<ilC9?6Z>czbzM}%~7Ed(ov4aHP)IEI@c([iu:_}&Utho6!WF.2aZN-z@O&Zu$,r)c[O>/!3xh|*f6wWa:.3DIi%J)d)$.8DHDC5|%8Q=hrt'$m;RJ):OSw0DmHzJ7Kj}7D*Woo&^_VM}s''n)$E-;whb:X&rpVt=Br7'B],nOp-1kS3Zqjr#iJXaaDV0#=i4mHbdV]B+sgJ:o/}/zo/>#/igyfz2r8b})';{'-IHy1L-np[Ti8%Gyl[vXRc$QO?K[n~CS%/8@(L(S!e6^sR5B(7pZCs=gMP^cj0?WvLCLr/f;S/|u7JwRt>4^Jw_UqQxsOR>EX>lk$_j<a+2#J{>CESiyYv[${eyLc)/z:?`?/FRN.)JYl7tcIexZ]w<|k+2w%;u]SNe%Mfq,GSqg%U-=2^.Gr/:]7RPZS^VMUr@`7O4F7Zv$=LX'h[{BV+#Zb4|q:EDIF{jz]4!!KVk~UbO5#I12]8A05T7P/*g^Zs~!orrSBq</q0360|UAK
s%zU7_'yA,:N|u%gSm0N3;E3.zS~$$YNsNf~b:P)DTcv)m6T^eiq/?^P{uSVVF}MLL<b^W@h8~V2xuM^zKfT/9uM|&W>l/82=J!.3)uD0`n*iU=E<zR-}VVfs*)=E<{2U#AmM#n16%_te(T5kc]=2FNNR`p<;C?voLi4Q.3#.rsJ5itz@fzLq2Ks.PAdC;7%=Rz.jp)u.v17hQ3okwRCaKK=hG:BqN#Y5}-MBB=BHQs#^H|s^XTf~hz4JGD,*Rk%s~l2o96..T~XQM@Lz04BG7=H6}:OHM*ydkOMn2aYm14Y/{H>`x9k>M(*~/8aB7Jt?.p<<^2[1r'&g+_J-Di{^2+j=bz;2:Q$.hCd3:X0_cQh~Kig4Y:,`afqs<A='N?V@J[VpsN*#t|DAuO}rJHbGG]!vu=kv.^p~HmuP-JPysboq@v#zy,}T/PxDj~4Fb_DHP>DB;bd'>=ZbNbL@U2_Mz%j,^_/|o5NXS;.aZepxzB^vH6N>tx$N*~!gd(/[2w=x6;X;X$]@(<D>V-t-RK{C2<>N[aiwSyG[@boz?`o.43Q={Uw=w+h/l(>U|4Q'X[5tL[Pz[Zom?TzWuiv,;@MwEFA
{No:Ii7]Sx@8z8>b:62^0c2AB=T?}J-:.P}KTwl48w/u?zOd`'N$F5SA;[1'1gn,4*p<-XPovc*c{vWQ*o91|azc!~rkC+#2VU#8gN^kZvXEhZSG4E?bpY>kwRd[w.wzdfC+>rn^&*/l&Kzj.E&Yj)jNLj/?<9p+Q3&T%<}p7DG7U<$#T%DgSYu0}433Nj}K'I!^P+C'1w)'6%WB-QN/ed<~~''_<L4dR/8J'[IJLe#hgslU4ZdH3nfTk8l!R?VBdDRh#<[U<(yRgGIBD@ulhmBE+/7iCf-.|*uthUO33MIigB3+8V1cDWeVn[mvJW&$$x7ZiBEDSNqT*vwI|8GXwBEfX9&BMb{QGsJ=,G..{-0kxPdPMrd0P5'kG8Vzykyn!eK/scac#B`][E`j|pn##+2#!F<xQ|IL<LjU9}NZDnMD/?jW}]|4XWH_Bqt!1,WaF0%e.U1`v(9(]sb=,o,E.DA2N9s-)ZjodX(3qM/g/3dWeop5-kqML0+;6apPk&pFd_?C}iQ+4huG40#_c3-GL,M,H^ds6XRQWuX-(tLqfr&t'~J!R4(xsZr/{-%0a@(=*'9p]mwSSt=.$[OdXcrS1WpL
#_7Xk1AmS,:``}&ru(*_Avf?81:2uRK*uTb*hn0{^aP}b-3GM1)|bM%,^5:=1%8xP[6fihQ3me%I}P#-]wnvV~1.H##Nn[-(2>q,o^e7SpQ=Y9'u__PlZ7UZo4xw.iy4I##)cNL&@(Z([[s.9}~CL)9.L^>+xnrAu^mZT>IyXCc?T/-G5p1$`)+o@7~gCUL<@g5#Qo3DdJ4%`y<FB.[%I)1jL5^#K.7w'PirSKHqkFnGZ/K?}0t3v7/qWn)WWsa{sEA-?il5/DAZG$(IN0NiZs-(O'qIJt2I3F0,9gz+sc+be>Yvi&C$-7_d8~x7S|SB^,Y<0-`@0T#{>l(&hOf2Y;SxKKm^FI9lNLZC2+$bS3l_5/%}8l>3XgNjZ@N{B$=mfFPA$`:R3J@lD4dmAg3NJl3Ml+{).J_>EXpd?+d!CC`f[tHvYOo*6VEoXHmcx'4?UYtC~?z)2d#S@BwuuquDC{(b9)qOR5X[rN$HNc@v)a}L+WPpYvaTA?eKxIZIc*Wk0BU6m2{G|zgJ|GlM?<T$hI$e;/mUVyGOZ>7VR(+1Nvt)VBsV>:}k2=sp;mwyc?SoZnf+GGhQ,:AOcq]s;?.Y]*g!
[3-K0|~p5HI~!@{6k>O+n'tj@x.t{9qa{B[bAvnAG91FC{r}T|y>M)^4oUI%jwBwz'RVa-,:Fdy}GS^.LZrhlCH!0sD+ihp9xJJcD-@~DM*%NZb]9#Wp(ZckKG:(f2:G1^+rVt<~[4CXns0Yft~iN(8fcQc0t0hrk(<~sakfccq?r94,v>w~e`Ft+TJq8^:)fy)?wo1>?)*|M@bxFu7O=ySVII$i:ULwi!.M>r'$sbSVa`')v82hXUb(UT[%.!DYT2QJ^.o6z+6HiOZ8m#1S+nV()@(?b_+2nG`H1M2y.Y,)/JNyQF)sADT#C/2_-ycaCrfy)G%8Ngc@t0_|Mf2dd@l(?kNz]RJPIh^6yS#[?hTFGW4zZAYkNuje}sc;@31+Q{g#qz~o{S<f4pgv;FgYPeeu]4rX.)UB,x:KKzm+s=>1w,XAOoq;N#1o[0D[Pe.H`#zZ[zO~Rk(A;VF;wUrPNo16;Z56Ab>RsZq&/wQ~(X,q~XpvJti^rTf%B%/~iJWgTh(p@k^*Y1O5n)Qxdg+%MM5h<Tz$xFVzhH3>VnjQJ1azDeU2@}lSX([!7^/+8:eN470X/mTh(}UgaM4rZ;bXbdn5
X^%MaNk5Bq#S`nYPCD=ehYyiia?~#kbHMfQkZct,}w5QClq)2!x<?9A&Z|b?,B0gW|U(nW[1B{j_KTwzgSQsSHqwDppRB38^{t:B`lG((;mlq=p>x[qMW1|GM/4lV%n7r(qFekVi{^i-^mB/+d;nH]Z>bmt63KB(mzy%'rC;Cc(;<oM<Bni^0ie%#LVPD{Ul>XjB9s4w,<'w#]!l4}0ph*vU%Y9M#B~~%/!IKSQ]Z#{6Vq,bN^7pPj>1(IQQi]i0Z'<!XY?R.n04*]epK>`.7HQAGNkihsxXcFW=t?e@u9HBHRlQRd:=~I)Nx8t9byHZD#lhK';K<##vQdXrEqV$OY~{c#*^I4GlJ!3!2>:E6luS6fH{S:?$p]$p%rKjy]7?Cv_,)|gt.,8B`H'ps2O8%+4tG:%Wof2*F)GmsTx:Z$P+Y?B!9&.X%2pO8|ds/jUrC=qPT}Qb/k!K+R~OwZW#H&;|T*%57G'.Y:Nb2)a|NXj:J&q;wiGY/f8;.A#s66_@]i<GC1h^+w!7+FJQ*!u_P:8<l9rqaH<:qshc^@*a|!rJS.su|HvR{_3$HiHL00q{fY6?em>]_mXjeM(9^W-6:5B5
a,M0!_<_MZRtKFe.vE.co?CaKod,4lBHu`r^#`Hlxf4J9^dJ-qbQU?*j*vw{zvs/-6i}qlE8{|g~PG^II0r8/Zy|w2U^:hr1zdNx'}?M.M7BPj9![?ztuh{&x1YMu<Fr`US4'#/eH%_1dLLfg|J)!wNf#qPofsf->*uFw5)zBsZT#N82},/EQ.!n,,5lU,~j%tcUNUM#&'&nwizKkrP*?mx}tDw&T7NC^f`D[xdw%`*od;D,ZV&&=zk!E`6OQ(bnCq=A}^VaN<)SeF4f.%qo+3AP@Jc6R?wlDS_2z<I^fi<-k[?eLbS_SoVJbjZ|1]a.tvO=%&t|Oxr}7n|ET3N]h5/C=pU]ui*z,G+XjN2H<!W=l;4Gii]^ei5m#G|XBk)$,-,/@sybf,GOl6Dw0iORT[8U#}_REgza%M[@_%)P8YSi0f/-d4K0w2}$2u,9:cvl~s)3ko4S;j]em?!aO/`*cjE9GFMg79_Z[99Nz~zo25X*oS@nss3);<&O,G}?9}^H:rTSD#IIOwj{uT~(GgeISK<ey>Yw?p;(#lO0qCtO!^fUGhbdtY{~5,7TNKt9Q:-c&{y_Ib<$}]DbH)hI=LnEWoG0
Wnf)siB~l]s~y,b61b]u!jn:1$j]h.2,_]jJ7pEJhR%ov=~F2yFL#Uj^&zdB@ljF=wP8@*TKnjedSF!/Nf3nM0]3%@j$l'zGQj<B5'+F5jg60u5=ST?hDPWNJBJwWeY*>z,j]83mJByma`Z01%j->w(b?x=Qy5qwe`WF?]/`JRGbg*HKk:Z'kO`^(tSX1%y4KE!kR0G%:ik?[!,v-z3!Ro,MN@PX~M(8WEbrXo&a}bGG|'xk8s`^DhnGbRQx#j%zgunF6]Ilq2,O^]%=o?fsB|-m=x~y^<qpp/@<1WL--xD;q(3rdHqNCYD2},hm<6/sQ#7~$etYN$_|Lz9xKv;KhUFmj$(r4QG1bPw,@]^a>0{5+</MWtssB=wV_{WLRtMhHLPYV>tv{ex$i#?h}2=tz%yWH`;.2S_gT,3;u&Ie7.YTt8p(/s|_Y'Lmp[V-xwWHr=0O8XExoT}9/r.w^1i>E2.$|X_a^rt5R>_je>Yl-QrhGs4Re~:<ebR}1:6+JY+u3F<$Q_v=+_|37C5*I;1lfrc[6g1|Nyjky-2)`8$}'_g.$C85:&J~ZwDNBe0E;kn1pV'tH#$z};`4,QjZZR$4Fm{<
Wn*az^uCmF_|cfoGLVI4V]N!}9-AC|Bz&W7-*{I{WFj/:A+7@/dcsU?8TJ,HvNXdrSA3DGSnv1[;=%Gs@+y6R@*Q_dzUk(z:+%}~:zWoO=Fmcb~X.fK39WP<uPUd?Qku|ww}WELo>HLU<T-7~'(3}xdqW8sSdKtZSE%Ehz4d=;$+S}8>fedRY>om%JPb=_~}4xR<:},NK;6I:b?^WoQfz=r$8y)Dn$IF2uhu0[riU*<u6f`2H9y*(Bw=_rssd,cvzD5,RSpW~]!be06UMqM:)Ls=,!k?]Zi=wZzcRy;x{]u/PWsdzxAI}tomu@_9/2dWJ]u'@!3-N'Zck6LM&rU~M1=#GX_?;DM(T`2.$#]mE6P>/=RY9*+2E<>[h7C96j|QZKk&=e>bW5&L*#!5H!aR/^fdeASYKMOS$C{vHA2)`4{sjW8Knj8I2<cWWED9mElx,wNk!L]E'b:Z>x:3-<7]zG;Tx:6tq34|V*%322'q|T45'?C4jk^fi3BP(}#&QnD[cmh]BZV5-p1lR&7oq9;R9y~Qd:jTG*4Xt3MOXSzH$EPm4#D@^zHR2.%(RVh=:~p)H1eKcy0=;In)[=Xb_j;g0@P6
??Y5@|w:(Ougr&hV=-hEX::E;Xx9Th%m~R?a>jP/DcZlEH[2iei{l%!XrV<YZHQ./+S_pL/iS3p5i5,K':`rd6(5!:5`w;CHd_HXB(GPTG5Im:d)i|fJr,t>A==AD=Y-e6V#r&c9(`*hd,W*R6KbYbj@MpR+BVI1D~}%7lpcijN_!3=d~[LF?bN=,%9K=32IH+a8|~pgf=~/s6}fv'K]#ZAl(z]yYl(%3bHx;.{q/ltmvWA&G{.##qj^[$8+n$0~u]R:KDcBH2'KqR5:VZv^l$#/]_+DZqPeI@4%d&D6eFFprji)8^{?:g4k`Es_$Jmk'y3=H<l.NtHO(vep.X04?U+rm-Ofh2J+W<x-.P;PQdLxq0=!'x,dH!twMfd':(K}S`=OV$:+Fu(gZQ?Ezhy<Rv!e]MH_f5&,$tM%2X40sjvYfBcD.,1psvPjOyOaFEI(105aIg+lJ|$Pk4>ONJ_t/|,;[&Teb`^M?[q9UqH.Kfoj?SZ?r#h4MZ@{u3UiH%*9AKT;nYBD%u=kN)W4mVB-{Ta|7=j3]*`I!Tfw|5-s}pos!lLI??&^_o!ddiSdG#C;`@K^BA=,Am=OV(c;pK!3C8id
k`kYW;v@1It-Dmoq/!2j,g/W<ak?;[n/}glpkfKvoswJiT0l/feJUfnDM0Dsa>id;C3xgsBA8pRh7I|Tk{(ui-ArY72H[L6k8)=o*?*lXJx=zU#xB~)0UNp_(>Kk*v_r3aNX5%8{;Lz3@K'X}){X8cr5tY`i:c]@]o>ml>_v:q_7IjG&$9b+cJ>Cgne{hZ_;UN-Bp9A]hkA]7TdGkc&T.9&gGkJH2$;gVEv${*3hl'u{.flDpoe&8RfV]o}7!cKd;aT=Nc2n%jn;[9jCAs0+rssKKsj&45?1]6XAo^JE8=ktu%v7E8_<7jFw'ILQ.$/iU@QCqs{a=Obv)+KoeKav*S#IBR`9XI}FJ>T;oIc0#o0vR:ezv8wdj<C`-BUf>ai,L6?(`ziFW=:0$/3?E(x&fy*;Y=*eIX,$2vR=f6i|'O;cS;pK(?llP@baX}G?(Ua/ca*3=c/EvD$S2WE._A3[^}{m(Id./`N<m7%$gOSL6@~d&s_qqg/?xESrp58^?wJQ0R-/y+1i[)o8)8&ATPSLDPU9FCPufj]j1wU=euU*P(kiAa1(FHlNEw+h$$MIexEy#d34o1OC<fH2)D1/YZ8$URRz
e+{v-OGWOrArzcOH!nJWjmSj9*$'i.S:^<8c1$cX2>*U0(o>K*bS'_&]wuXV0I%G5me[Tv_IOHyZ-?X^.UG*oO5u0jWdp?^u=6,N+j9rni@xIfDdwyG>5Sp:/cHVoSpD!Haa-jbti/lo/OHMt+`dA?2ye!!P*1F!w^X0~{68mP)3>bW`<`aRlSMB9xEpWKLjAL=9c&,cp'AnZ.,Jp{rxJ$}oq+hdfH5w~*L;BNsE&?_;igEffEV{aDx!oWF&4j>bb8YW][.&STG9I)'$m@:mzonqXUi7#(V%pk'Zx5RG;h4=s-C[h!QVgTu1&2miqr(G:V*uJw($b-|>tLGC2vqHJ=^iY=%u5<DrFW_r)(M$_VaJEFA'1P)1^;IR)2F+jzN0R{)lgXdh[,*TPC4e~`2v7}![t)Z}6uB8zbrxy4X{)b}v,^lVx!M!.0-2S3|sHY!{MA89*c*q()M&)f}<aq/0N?Nhu6+dxw2P'/7k'_p]4Ug<Yk{ZL_BR.dnU6NwU]%:As6Og+:$c<g%5,wlAL}8A[5Dx[*uFOsC!=nUD<jB:@WZb:zUL/{p;HeSM8=X~PIn2}dR76HE4fo2Vue_6|~lTYd;@
=+^_`qjn8jqQ;5Cb5IU)B:d.;{}Ekx5C*jJIM8y|3K2hIm=bwr%^Y2!k^To<=v28=5Fe@m=bla4?J60}y5*:F<gmyTRUJC9vBwWt/]o$L82S1|kPF)xp_V[[GcunLTvzKFA9wL`GSUb;k9T_BXm$<RPywRRUoZG+w+7zP);/'&}|ytVBqaKQx,QGy<0_nR92/gI|[A8PR9vW!zV;6&#&/BJ).~NA?|S.vi'lZ//v&^{^Z7$iDQL+Z0V,}RWcY>VU*aBI.kMovJN^|=0?U+mOcFAP=KRsn)10Al0WQDRUInxbtliB9v'XGN2i?,XK<t@c`M~tyZsDsT;Q9t'by!3q<ztCqQMAT)%a>6$`n^wwsIzJj}:VJy5@mnRL,Prh[9[<*=C9TOth>A[jIB0@;xe,0.7SV^##CydBAXrq4SAfD[eJM*`F*;8}i1Sa[N;64'lD.!d,x;!70tQw_S`^~(!uqg{T23z8O^e$_<b1VG:o*IAs%hEnb4cwY#oT}kgJXjADcQ~ZT}vEL>MFA<gv@N[dCBYLcV{l95'*tP|7T@*1):|j2t;Dbh[tcOk5$jf5T)]zY[RYkc(nDWf<''(=R$iGMd;+
6oQBxgrW/xY&4tQ`/?vAxK]9G_T`dJY]>JgM}edRCCAq0gPO%RSSvX[q.-zzrFvJw_w$|m5vRhqhsm|=X%T2Yn6)5*2Bp}E;PKfV4j,P'UtX^]i7O3#Wm&:'E;zw}5%e+gtsoo_Zc+A{U(9yHdE/Y]:gx)~COmaP)|X4e61[8(N<EnZ#Wl/?Q=h7)0ly|$%r?d9$e6FXT)Me+h(?fc*PM.n(7zHP|<O/{_X.{J(C&tJ_gzO]qu%8fI#uxB8m$(Hh@&nVQ0%CaGQyJBf8;^VMSS[JJlWAtwb`aI:^U,AWkgZtIJ3F7l2wj!(l7FTasQ3yobgazMRSZ!0HSGpDeLNxFYjU!B(Tbj#r]N#;?VSF%J/h'LIaYkrg3CiP2yV%x}^j!zXI@gGSuXu:qjsPn_#]x61nc5=|2ip;0bG?/Oyr]#M}21{6~Xj0hX[mG@eY^w6|o[;3c3Qu5%:,Kj+%9[B]0wL0{a9f-}-wv;DG<ir[S|Ryfj%c^W_luhv|5an<{t:&#E:gx]E<y.}IUg[kd$cYoW%l?Fy.eh@N<sTQNanev0dE9a^9m$1'r/6*taYdT?/D>dKK;o&$H-=s<M&>OLZv?E,Y
=V0?Mi*pa4}`LggcDH9JQi8,AS2Y.d:As0DN/Jijuj--%7?nbT:WROXXI#-N9Gygn9u!FA&^W-~{X8we&$S3[B?Wlowl}:S`iy:/V4_-:EN5W>%6L^+3E$eEAYWk/&'(>_JP$g0_z]h-_aEi]Dks%l[yl4go)e=Z]}0q'c6KyN5tV09(8Po7u!>d)Cz7yx3bzz0;*_4_y$6+:)+q4JtI!,%fPq<<;UIpCrF'rVa0ovWW}j.lBI/=tHN>d|!Y!(C;f*vO0u^I`*sc/[nyAwsieu_JNw>/CP8T{/S[&AZ@_(OCT[9N,p[JH%;I=(dL6>MdsY7L$!k(N<u_BPm)!ZE0@fnAA#Vi?H9ZHi4|2Y4vas@=0OL!AaVOyUVNvS:}%6$<O^2CV$5,g]~#AfV^_$r8-_5j*S6~w`flDT#y_E;)6>?^Daah9QNCc^Ou7x%n(yk3W]7Q-,HX?.KAZ:<$_M4a:|RcSxV@,y;V&xqR7T#8+ESe!aX1F)`^vi/pG'Q%L2_GOra+~C@l_}A=vo'(qHS>02;mOay|x<<h|idw%&54Cr:n@A{)72(X}qX@}{e0k&:B[yc'@P5]wK&K$iWXI&?nbdG2
9tSz[7bx~oaSK*3R~`?}-o@9/V|&L9!sK1?w_6o$CPcM<j%5?/EJe(u7`10g?AT5h)'*/g4VlyooqN(bYy6Z::^oyLOs:tZ|ImP[_?<:{>igi?nPfv9%3%51C,@N*J*FJI@`d`35WlvOC8k2,<QU<{&)OqSrJ_x65qYK?z<rqX3/QxP0@9|Ve3b$L.>!tHAgT.<uUf.[~*x|wbyFR$qF[l9a<?f}hPc_K>,F`7A:7ZbnRG=6x@TJXwlJ:GE|8VNfiU(T=Vj[cDqWAumjk{o~q$&AJ#dsF,tZhZOT%H%n0a3JA7mp*Eltt-4ba1.N5GM7CI~9xA']oS9QABREfq?a7GDn'q;<oH%hn,o(_ugPV`LY]8rB2#zD?`whx`bF1bHK*u?0?S.0HH*>/dZQs}@}=~o|u0.1,;d13KbPKi%/zBO/5&'B,$%<Jp|CRK*`_XOT3#5WENtW{0AmDa<}]N/7/Zcu;(inP')6K(x$a!v&Y3l<UrbajHxJ+~-,V>8Eahl;Zi/CA6os^cAYaA.{QHA#J#E-wU)q5}ovZ-u'*Y7[:93gfkK-8Qr]&ql5X+<N_L1t?v+!iA{!8H-%_>WqG,ct#^j0
T]!QhQpU[<sELC9j@nE{wpIx9-r8bZXd%07~GFoOh}/*K`vvN-FG{0$k+*'A`M8t|pOriEe6Y/a(@diMeBSo4-eVfYE@&efo9E0GaLyVCmTpG=S1vwtI}kHzQkk!MB`M]:*1m!>C'^)Bk+N:Hk,+ao}$KbKRIAnt?Vh-=30kj.NXd~>(91Wf4S`4S|q|E+K7DN_r9Xb|G8oN,Q&f-}^%)Zqu1^^CYJ(!aCv`{kWm~iVuPX_ysx{v17)*DPMabE_[aAUK(hO77Dg;q,?`~X>gCLwU|X}d+^|3mwH20y}4BCL[s69L>zsFdnn@<1Jhy-q$j3fTrGWHIt2/v%Q{1k*b;s`a1Ct0pzTLamb-e>S-nX_pc9fx}dtV'H,KS(j5unUk]Gzl0`c|JTv!aONjDB)Lin`{k;k=gP]{#/BpBKEs=O9)x(]C`g6qMDU@o|[X]&=p+kzV_y&3/CeXebl%(ff,Y6yCbbmlI#6#+DzB+[CbO~0gH?2#=G*d6S9E[d1M(jcHM>tL4Dr,+eEo4z|p#EcR$]x{-4hI75y[_hkB!V.}|2#WC-j3q#]o]fT2ubSFSr`aEJSC~Ij*b2)1GfHs$$v%*_~}
j'M&yNEjUM+l?/W2+4J8B=1;D@?.ELx!TU?2$fr^<Tue~{?mk;Xn&Kqh9EM051tDbfp'_kLF<k)lV*Jmqrw1DGBu=C(H>|Bs7m-Qg{yyv[NWx(/-mY6@U__v2Xu33~)Bp$QzTaWzGT4~=-&4ESukaPuVSiuYkXZV.aFhJ`9kR}BA}41'k;kvM2a)Qn?d[@GToPU`J6`6mskPreJ5m!YIk+?X2L$d]/bJ]Vsw]3t/vjBgr1Ya)acSMUa{qAXDP/AkB]YN|s2V(^;1N[e>%}TdYb(T|YHGl1BD(|-yB`/&*2zwd]Wz6QK(?xNvAEIo&xesTDjj;H_3N&LLThgUoG|mvRJM.It!%Y``kNtRpW~#qNi:DBZGykA4zqPuU#Yb?}Vz.qdQkus9A$GB~@<LGuM#Qq{l':AJ},5dX08!r2`>mXm-n!}gIK}*x/9yD9R04eqyDShme(~%8:sYs}Dx4'gz)KmqSk'2d%wgpjn8|o:^~$eU=NJ%<1-M~bqA{b[jQ@dH/_TTEg>#:gNd6r?~Uonvr-Z7CM2Cih3}nd;_!=c=fnNh6'RJW]YJJBWi$?B>CgOEl&en7/FN^-=5v2s@);N`mB$1
dU1RWz9et~'R^p]i-wM<9hQrKfZw%xV6p,Y)fS$KF_UJdX@dH6sM@c>ia7?{6]>yg?<C|MsOU:G)y<>e-0nBod+<0RVt+_M3J6edKbZ'[^>`=X~t3FWnZx(D^PR,MJ<^u-2$5G5P:BqX-%1NPcRuE04{k^WI?BhXD#tQ&fM@~[j14H)~#ysVA;g9v$t?we9/M=Q>1ww3nW^f8A=EC55l30[hX9wO&*8a%YH@?okDnY..+,}sIf/~1]6#O:rf|Y'@[0>r+]&N`DYl{jp!ec7-bJa.$eEo,LFu*5Zh?aW)R;M%oRe,P=WFd:Kxxk4ebplfzpVfcqGd/6(dLOQ[m<xA=Fm^}WSG#kydT8J.P]T!~{1F[H'W;o6-=eOw6+1)8V_v@RgWCmkj|F-[|Da|ekEL->+H=:J@;j.wOv$6KMZ@eB90dGtm+Wg9<.(U7q_TJ`/#+8,&C+v.K2ra:}ujbYAe=^e=`Yxy(T/@/>qgH#o6y)yU=,j[:OaUN(ml_FWMF&^Kb)#YBJ?Ory#ncu?gF|CErG0l1ex+GTnub4x6V?Mo|.~(2pfUaR>V>`1uPZ3yWm,(%.`i.pq@S,xd4Ms%@-z#2`I!
U-aYo&Fp+hc5iA[pNQ7AQ&#1e]xuA1%DL2NjX{D6Tl|ZhOFw(YB3:Tegx1%Apau`xz`^l!S$3#l^(&cq/&c)UaxZtSLtaOUF}a39&)%HD4DFE4+f/<>J{=VF-,W{8ZU8'SCLnpOb7+.G`oT?eLu&5%RW%o7k};g_:L)%94)~w6h'g+1Gxr*;&YA*F)vzD5J4UVW7;Zplv*aw+'[*|{HprFk-odXSA.Q]$HdcGN4n*6oHx.sPDU,h*#tAo?Q{nM4KBmT+Skfkh92VNFcu1df(o&AsdQAPI~2xRXe<m$cp&eF,sDEkxv_;]*1#x;,20`@/`A[@oV!|m%o-<xbe1n[XgSek8w(miI+LU2VyWjCONk-PAC)rzNw;=GZZ]lVX26Rl:hU7DpGjO5|Sw`e|O(IVx_62jn6*+He_>eR}@H=jtQw-%LX2fB(gYF+n?Bp5[%|ic-MMH_X-o2>D<XTn*v3Zl<n+YIso<)mqUJhNQfssTb%G|(a*xtf4#MZVEgb!-);%mo8g=l#k,kgD0(#)E+HbogT!Rfww}-`BXu[=DiC;TIVe$!$G})G>.C*_s;43ZQ.%mb]th.+4NN<F2%OW~]gGHF%E
TwS~Y0RLjzL1R(^Phf7He<cj,K2Wzps3|`p0^d)4<~i%}=3tKq4PNu6TPzX(g^%#U~!A6KdCbB|Lm:eM&xb;m=>$#2X=mMh#rLQ};I3B>OEo<7aGC5ah_W0},b+a0}*HY/|.G3`A=Th3]|2i<|PHXD+Wi/x;{zQSv!DN'r-D^-`+5}1UdU36da3pL#G6i=:{}5B<B?1%$6*Xvh5rU'pR)wF:a7==I#JHz9jNjRtvn>I]xPo[2l26.HU~<%f>6XR*D$?j#RIgk4*)ZY,>5^udyw1Oy$LCd-,^R/ZI~GRvf+rE4:'$~e;buIEhdHLs|0mkl>>19Z<SMRRu8qoCx^OLu6~YLRx,>F'UX/71VHF6UVe,hA(]hu5HmtP$zcBV<pecRG3XFS%)lBj&F*fp[Y!O3vf2hdeIHd88,<yOF|9cG9BZt0(eNn@vtu^.$-9IPTm>coi*;I#~f7M4^#(iZ?H>vsfR5b|0[ZP^=_6c`9h}P{G/}u+Fg6W=y@FgOAvn2uVoMpbMqVGD;'gS:QfrRk5,R)z^T:?NQ>^N#^?|.M-aBQJO`zL)-Dhym}PP|{})f`G+eqWbz+4f`qCoejAvVSOL*$wP
@q.N*~;1~u{T6+hW`~N4'04vWw1q;ty9+w/y%-%qp^Qi)P3Zb^aK^k$`l1IU;7sQ@L^CurlJ7=}y_xZvqeui4'GQv@S}|_Qx*JNKDtcrePA!Y/29ZeXYJ-t$54Qy0S%mz|qHw3@jWx?aMdtxmp,;2EIL]/Y~q}e$DGv%-+vTls6,)JB]oO/-nP'7p%p2o=UB~O}MKq*2&BM)rk^X&Jh/t|JUq#h9dQopkz>1|+wN5_-$>(VEE5*kk35i)RJaqaBy&j@Pxq3:^!i/k43mwQW2qkW20?n-&0#$(ZG+5ToTz0NTj13kC($L|X^V#l$8O8?_WqhX_di$p(/o-W])%;^^Q.vBobxpF#hDT}{?jn?7Pe8'=<ecBmBFw(7X%_-%)]4_CY`zl!-|ul0nY4@X.|WAd.Nto7.*`FW@'D={R2)]UB-F'K_=s.E!cqbUoy_h]eO(]Nlb?,L{p};fcC_9A<%hFoI$q2}Q17RL7q4GKHV]Wr[zW3A%qy<'U`)sSySS3!m%`q&_IXf?zxl[Q[q$Ksy86FaSfSVvwa>vHd+[7O7b2Dh;0x82$v+8$9p;Oc'[CeEUm[=?Vbs)yb_r4xqfT2:2=SyI
_)K$N+cWc$[TYeKZ3Cy~^/1`G**3|HdD3(>.mN+pai/.;[aNm<_dE5e=ppiMff&xSwUE#wFtq7t8Q'.w6W!}ztQbC5x?E0E}4O<a2eH~/AyG{'j?DA64:3pc8z'<Tya]pgcOs%*U)*d^7Oz+0l5l$_?ao9?*yTL:?B5<F+j}daZyeTm>$tk+R([A|#?VC@u3V7A?04$E.2J3LLyl}/{WJzov*}9UlvLei,5#.Q;b-/`*KbA5!mv?_#HjGC9w.&Ub}:V*-M7A~SJy:C`+7~66!D2S^<='3'zpiOJl1d|[F4hT+++`L4U3589Ij27g>pBt^LB-/:g]lG3jjB>(PD1QuEo?'UQM0Yw*E<w#mio28^%mEPVR,}d1`#hn)n=]Ad^oPcF9C76;$x2zY^DgMO,Dxr*(FHqf2K4:$IVoQM:#*pf{NYgiXhEiAe[@z:f0g!eQJ<HHdr~G|S(J_'~m!TnIA[0_)N{h^f,&4BK1}Ux6tpQi}qW*!0DoQDnb79}z2IT09Rq8'+BDJv2O;CvgYolupk8&rY@my-W|Zx$|uJIUUA;w~rF<5%p/8d4_O`|,nlX/);4U-K6l*_;<Cw/@3<(a-U{,
PsLh!9P=P'c16y?7+pXbCv5n(Jp,Nuy5|})n.|g^ZF/;'Q'8mD|i/Q+%b)<o(HyQ'L<>.6p&>+$Y#u{kuye2eCpy3jg,rT7.Sg]A.hBay_R/u;W?zC^Cf1E<6o0iBH^#|h.*}#ZCz,527sCfHrfM.RkM)[v89RD-Wl(T9@*`8Q[d`EDqxzUmV}._/_J3g;E|F4IxwTLDJZr@p_Mh}Hq+u$|P~`jDW}V04,c.X;/|NEL$9=J$^t.(@AO5^F?,SL0De'@L}{97D)'Bw[7w&F!$%s+PxhOJ}(L]$-~lA`fnI(5cr~:<y7QEO@C<MB1eE]Y}F1w^+p'1?O7rGJ0#`F(.kHM[1N|PC;9CQ_=%|ybUDf:;@)A]iBZRm@s*5&&Fu1#k6@MS+F/gIt#?[l35<:%-_*g$MC;%XISk%al.+?WL7|f*at]A;wFme'KsG>%.@MS@<UHbX4C0zGc5ta4-{^99MVtoViQ}8e,;BLZ?NRf%081zBnG=+fBeE;Q<;$]%KE.E`~QK4AbHv+@0Ams';6]*0oEF6[vp@gW)2WUFwlm4>/*xs--0a_I<S?&?;kT4yy.C!YddT%fHU#A5o9+_.Y%BfSRx
96$fx9G0ybvf,j'F2-V!1xS?(iJ+qgb/@fe?5YHm,4Xx8OlQ#&&0JI|99f$|iRCP%wLN{Acrkj8g]aMqw5g5~^Z]^vHxf*{r'LT]30xAxP0Dh'Jk@aPg8)-HI95*pEXcL8ZdXg^99&)GS5c9`xUs}o?'GK|U^p0a>!^Bcb:xVx-!`!>q0eVyUpi}*r{[[&fXwzb(XolC=XjS'^|K9HnS'O|uY~6voi&#SS),etB|Gj*b`6.)Gcc+3Gem1o&?I^ab%`I2s%C1_}=J~PaTijJ&.EbN;y9R8<1atc8!9&IH'yE3O';UG_7F7*B;kXrVUlQTQ7<ddiLm$Cc?`8Da7^ty:m,@lmB~0]9pG;C5$Ca9aP;NqVJU+P/]-G6{,L$e1b8K6,*qU)[CzEvw7gPr9':s02g2Fvv`VxI/9P9inUwgWVRn0z6KtkJr]b;qum&,aH**=d.Pn5JeMB`bc0>m&|3FU#F<!{Mg$D0c%%F+%S//yIRxjVI><3,t$P51&k]!*C8=$CDd~&}O?D]?#lAXjx,3&'a>Pv'%rSN]-d8m!Z1x=mR#)q>eDH5,@HI3S3}t++{dcJEY@ysQ7Jn69r.]LLy9lvcR
(1nXb[|JE1`L2lTC4x+3as4_;Y!t)#LkNI];el.F7:`0-c9s2E]&6%x5nyQ@s_ieSp4N1-s>_=lFV>-bR7TcN>Arol}l-f$hxV1zktZ{grfbcjKWOX8aylb;tLF%YzghzK/YB%D]j)m!gpFP0bHQHo==STV-g_:-f#xkTc$M)AouoFV,=bW4_u%}>oVkiFl0Z4aH_hceoc7I.Xv#U25E66Hztkp).rcOA8mTv`TQ>:g;ic3Jr(B8cZ~Gi|Rb|U'C^|o-Y[QY(g;!>+,q_kk0q30^[$wFI`~<j441z%ix]2;EokK+n<4ZYr7.hfb(Tv1IMde)?I*G{7?9?AwDTE/-SKTatsOrOXlmguubh~)vZ%Cv>mq1|43~zq%Q3c&+A?J;|/xKzeb#z8RPR-<k`jVez1YnyD[t:ULcHU;wb%wO;k672c!M:fciI<J2pO8`fsT>,ywa1]JDH4c4d;8:H*}vf=_[2m#J(YVf%dN-<rfaP=GAT;]:E]#C/#/,aeY{N)Zb]Z~n>cQ:&*,gp{K+iXvGCf~@8O[fiFfxxQ7bJ]a8{dQoLjc^g@p/#TNtrw@*Li#RC8T$`G|n3ANVWfuzvxT|&Q|?
R7:/$byE?HnC~0O_@NJd0YXyud!A}@EAS4+DXK-)PZyX`nm!Hx8UfTq0)?^=Rlq')=3A0>:DNNcKbBIS~5x%2`)6eooaqd`U]kK3oXN@*G'oQx>'k|mFy/mvgV>#!.zU.DLWEey@~2W<?N-(=(>?8I1MLsU.@(&Q3<{/=D8O$mXhqzU+]C;gh{+QTMQGt2Mw_7W?jt--}?kHWi7=yq=_q`N7YaJnopm3to1qNjdOAqEgqRm1{u]`8*56{e%;<|~gp,,:Z1-*P]%:r?CoAvh{z9&V=!mdop_OoNKkUHNMD9pYkhNIxccFxS??M=bRpMh6Qhm^HxXX'w%Z]V9Tu$~)(uRsFz%Sw)Z~ADFmZjFQ9Wr8|X,J`oD[F47+y_AMq5rT`<tpiu9O>=nRM5fD53z1o&|Jt{/_Of/.4#@A+IC8O8xhn)9W8QQyHpN,*6]%DE'}|yBi0oVI!1S'qBT&g!i+)zm$L>[,lN]bc`1EW0vzVl*}WQ;>'[2lioGt$MZ#EZ38[WaOFzN[dtE-Rj:3k*+_h5QhU=zAR@T*qIccJ8Mtgc*wkasOw=!>x$oBF5opzi]hZ&=aR_5&o+MAYhOPlbGb#qDe
TPH-)X{?N9FF[@I2_:}'9zB6nR[slZXM|Nr.5S7^0[*Ww6b2ETL?/-b6Cf=?Ns9Y:^@z_;eN>T,#V-jt:C&=FQ29>c.sK`*',0sH}qW$?K1GP>W`d<oOGNA_8$ez4Bo2_2;_q4}atcTUN+/U30Ao<*Zey{Sl5b|FlPXrx47,F`U2h2WN6t,|.8.fW~4}^AIv4irQu^(/yyM;G}t&1t-)t5-3lkH7DQnX3@VhIvR!@qK561f6TW*nr@~WzZ]Uxico)|C|XW>aU2~+Q@=W`bmLc,c+(Cs^T4svEN~3kH!AWfdS>Rw7b0'1>aEY!{(d98I>0<i3|T8_M/nl!oN-1PbN#1|/m210UE-f(2(6f+!jy<xMSm}m_W/lJ_bWZlc=llxZY2Q}wkoz*e0U'~C$tdvlSzd[r9JoT,XULB_|vCBjMoG,P&Zx&FjHnL~JVO`bSsX;&UV/kDRjX<5&K@ne1KX/u,PDWIB%m5>e9m51+^$Re{uZX,f[yKg]|}'MZ1#2[+lt9'f?7OQN%32ICo5teSH'p@P^P8A>6Q4c:8'2@=n(IFUeB(><;aT4xR2@:t=kcBEaR^Gk][B#/7XP;.NZ%s[H_,|m
?|m})oQ]_>L?`!=A6wb:FxgTdZvz]1<(RhFF/Fw(_?cf+Tt#{|Qh8vau}i3=3W``g|)a>!=Hd|YyFA6qL8@C%XZjdg*xH<j$M[tAi(`~ps$c-?;e'_LE5WUBtFXQ'!=eo5G6+B0rThI(xbOZa2}f;[kf|@&:`CAX,'.X?LjMSY&5|.u^-lpxUfu@>?q02y&`eIv{B}@,~k_QZW@@!9p/r)>O9S]dN=)#HgMaz$1B]An|S@Zv9:4X}1&<LM$KONLyIyaqld-_dcNti.RnYRre.Di)*ng.$226Nh}j/nTshdSdXcpWXLN~PyYw;BVU^JJbr}ku]eX:)P$Z>FP_{Q%Ei`U&;3}xj#oy1K-!N#[/}-7[M;~B.7|y9hW{7pyE@pNRS_-gmB,e-_[z-_kpRQ(H>HNhgC!2V%3.B+Y5uX*Yt/=L0Q0|)cH9!cAY;zt9MPf;+{a;{OHI&/U#z?vn=+LL*ag%,H'M^3s?:+6mU_#O2=B%W2pS26]D}f9Ggo][Ihyc=gdoKoMg?<f.T8)K=nxaVwdf0_22bS0r|/i:i/I~==qNIRqp+A&^^BKd;kKAy%W8^<q//C-z@f;kX5A&)^^%B$Iy
0GSYjxp-j{a>1wG^W:)CV_]$.Ab+jQW,5/JDl<dao%=:x'[0G2fUqf-Twss+3HR5R5,=,fu27Lz1ky;`j]yE,J}BK!z1D/<sp:|TF57fn@TU0CN<IQ-eul|9!jGhz(~Uhl+88kJGz5DMXS![5nh){$z4GP*+f/Vx64kN[CYNeKc2fC)lbv)B<mEI6<m1.j{Lp~%l+P0F;7C+0W5g;:]tQvET:s%iAj]ry^(61!L5{F`y-M7O-9kzIG0?S*J5S`|Ek1Y%vCnz(QCh%_N+56&Tqmf[BM}A|40k)!eab;/V6ctKtGq(sW~JNTg~cW'x04ajlm9S>>3R/||Ydv9~P#9c7l[he?>&!c:A@dKDEmWl*91C'p6RP2Xb`<-A(Qh##pr&6^q*E)qjR[Ym6R2A1'=&]*!bBpKt$z<qsxYibw.l$Mpr!FP'4^n5rqYZ'9k?EYw8}IkR-b12EvqK@Gm-inr-~(5DNtBBJiCyiXx9(cc7A[<.O!%7V'(<nK0;:z)rh&Q[F|O2u:4}F@xWm8PhAxc1DI_MaLu,V`w1/&kw>a/@1`|i%Ft_Eau`KY$qOqRBfX+w:i_hwVD<`BZTGvctsL{$&G,a
*lxJ0:ZuPA4$j/D0!f-I8~g1bX65i7Fr$brgrMu_~0%@Z!-H&!eOac_LnvYweHzlr_0`{oo/y.0UR[-54O5pDO%H<FM<#_h!qb1hI[rWRkEKZP<QL&z^CYUM|ES@9]~9{D6x%B[zXoy(2[m{l)PcHGW~1S.tTz)R=I0Sfm+mHtON{`Q7rhN^CH~_wjyy(D%cx2/&CljO>-]bv,SGJn#8m'C|bF(I^uSg{C-P)LKz6R4,/ohG^%|[(FH/?M5gwra34PA%eB^|C;!x=}O&+S3^+_5T1$>B9K&*w.Qr58vb2!J#R!c+fnOOVaY&%c$sy(/NF)*N,lNM&8>Jcu!M]vH3(VD&SdNI:,KN44HGH.=%ip]W<+09ipv:&7;!t6P$PM,b}b;fM4d;MbVb7eXPE}=J20e?{#(UVEu#{3L~W:',Co.YX..LcI.Z'Dv<(,#~?QzOb|-p?T|_d3-DrJc$Lp`]!ZS$k(NPHS^C8_^.1%Be3w<42P)Lq->cIcKCgh:oS8%{=zi|}d2-Te{<9(mNX8_/^-%VDf22Tgx_jZh/N&5V0C5vGm~WoW,~&jB|@c'ZfBm0GiAuQGbYMRn-]glWxfc4oNI=
J-`,lE?&^S<+0*XA.rTc$n?x@jaI9)GmmCP>2<~6uYCkA^zHB~,a#HR,}+fo@!.k/M]dC==|.0pYjvg~}'uX[-qy]j%F687dWm9NazQ^EnY,.IRgiOc}*i,b_|]1R1U3rdJvk4e+KuHaUu$fU*dt5=8vZGRx.jz[l2v^S!ek+DH{[69wi`g?jPJ$4s&e#ZeEf5x0]#)JKz)KBM@8cK6$p*r1N>x}lO`fYa*~_8&11]#)^Y&O{n#/1UIwvdV!G0o0I=.KC;7xIdJX88$*en&?aLZ{PhoR+M_v)BM!U+_r5xxk6`g:C~'qC>)'%RDp3aD698-T|Z)@ypEv^71{@@rA,=%rQ-Quc{Yz78(w(/vepvsttw//9F}aq_X01gpGw$7Jg%W70ch'~PHfxorQb;M4q2jG2h?JZa5FDrT.V731.=kS_*JeZ9BB-V6dBr+v^oZ+%n>`j[U{ciOM)DGf$C&*;s9w_*sTyh>eP#URM7hRX6.x;N5Zo6UX3?GivKr)J`oTrA7z<$lUYZ_&qc3jJSc*&=(SV{k'3uiUBucBqdLXgQFCe'p+M(zE-;h&1y(4)]g1,HFI?D:Ib6QcM=;<gu][-!_`
F,og%(4_NuJIeGlN?ihY]C@hLKHRh$3KazH5jIj5QX_ngJq+'%~a,]0&2LofVVHw-e6X9S@l!hR}%`d5u,CgI7(9dG@eR58%Ut6hK64Wy-hTnME7un?SwLF%4CFK2IK:9Jvkr_A'HebE<wE{!cB(80P9OHNdNnlX%}srEEO7d?>fRNgi(6%<JEAKTHQ:f+LA5K<Wd'}($]0TlwF-OMh,fTGb-x(DpMl>8`0KwJ+iuhw|nyAh/N</Xlz,_D.eQ{A6:MjjhDoa,5IX)T)PY*2=~t]R2X-J]1!x|I(>trhqG[+@d|9-Z>%[%D43TF24TX%SS*i9uUD.TP8'_>gFE<Wpx9mDV&3~?#hw9aO_4jnQXJidAvu41ggY@ZRe(guEu8.%yS?sv9Q-,fv9w=K!e:EhFU8w$I{YezPIETn=WlQ.U>kI-fE}v&Aud2e%lA1X>zkQL:R6|'3HDpC]o]0{M';u|CB^O._u.P~E[wlS9xG%ZdQ:SnXEVr})myX4[xs`1t~uBY}9Evb/DI-D('H~iN6M~Qf[bnuD2f0noP[n~RgD/L=Z<fNSx#;m9MZXE/Qu*cielf!MlY~?i/+&t-G7;Io7/gSj
j?YdQ=eQF0_hS7hR|a3iKBY2vJZ^'<6Y&:7Z98tCXVaX8.'P>jG7,`6kDjsn[v&J.;?%.#DL=8wC&%Q>yU*t7jU}7Hw~3@F$PZ:EEj;?WhWW{_G`4I8@lOBc~Vva5J{'!3d},p&}#96L{Ert}5+O19KUG}t~S*26Q!YFpFvw.LuF[uKi}c.Ulpy>46/+s!tKz>:!cS8BS4.57[,m@w|LII`e;s!3TK+:IIR5Cm)!WFv1sH1*si~[H4r)*roVoP6ShB8OFBE)?SrEgU(68U9t|+r<RS~s-7'`z:Oh8S`rHkk}lJlXOcoE9?hB=R6Mf~CcI&c;]8*1.+rx0!HsFE~}p&fze^5oJ($;St]|#-_^&^vj?tU?f:=7G!+bVIgw+s%P~Zb!gh/dr3ZQk^M=iNl7@K.`1bY>ecV~MSq:,3kWQr%Iw$/XHJ'G[wL$`/eGaX_w'nA^qPK<yNnU_a*Px-mkju`,~kfwpANU@9'yTU^XuBrj?[PDH<sfXWhNBNmwn;a%+JGnzxcZ;R5{JHc/e<%E*<u$!C!u|oI?hA&c^ysAc[K#E;3wWx;#3$`b@y(~^ipiRVO`=$Ps#c#9Sv+X?d0]]7UC
$SK4;@AAZucqUgu7ojWrb2/ig>^;RH#AUSKe^kF`r:Ow,'0XoS'p7!+a(FIxzp#3/p!b<9LabdNL/Z.34:%vdh*YufP:-at?27E9${&.@r%?t;&0Rn-=ZNcW&@Sg#UO{9):Xd[Vl1=tDzcqB7.Wfh}g<yG}}D7sOZjTV^)HMUwf;s,kClM?NGMxN|&&TJ}O!S{vPc>zOpyYow$6dS~-pcof8vw&]vv=oD~e<2p)vQ'onn8G)MK9MV*$tZ=%yTb^@.d`-KjdC`?(Gi|8(@E3J5iQVf1b*N4n#x~9K_~p<^cIcQm?Js,'?JgH>,ckk12Hc/U|xsJK~&LlNKhc9U.9%J')#5~&&$-hjH_NfGW/mQ_x*TaiR?$R?dVoa.R&AZiOq]^@tn}^]g_r)<CH>|Z^Ep5+X),@%8yPBO^lby#gg)At+jrBBK3wJ&4EL,5?Q?wY>dYdJ6aSq'[T0R,&5*F>:|V*QJ{$WGT**:Hi]'CBY-N13@#r!G5n=(AG:k9'Uirq_j$6BNXGfFn8kkVa'd#F[P^_lw6m3klgc,Aj6e2?vCX7[(n%`:+!#xq>Db)(`b9QB0+UM7,z4UJfZ~6aW?di%]IO_
6#^W6{qdEP]9]6LbNNeu{c!?ntXD-pf0EMimX*Fh9,<K7^S`b5*=2Q1ftaGW|[B:^)v)>%<$6;`:=-{C<;KIAJz4C`-7Dnj{K6sUg~%[K,E&!tL1H'5:sfA%.ker:'e;6qP.=U9JPb5HTNYIA;/Odm8q26J^jN06[cm]#xEre2-/E:x)e+g>wK4K~r;YV78-U1/HCBOt/CYdK15tOF_mbDC:YQ5#Nxti>)A>$cFG=*V7ZXx)EtVV!_1Ytqj?unK6n_rlBZO*OB^cZ~Sa6bm`Ia6d8|bd5vLD=-9Z`KtT%!_.wFZ!~xfO}KD{5!jvU,#t3p0ToGXjVN;](:e*:<Lw_xecXI|X;<I9|YBW2P]([J-W]$q_o>Te7w@wU5bO.Qx*l'P9aHqB?K&u!9iL$sFoC%7;b@lO'Iq0[;VzH??s$-jj/lyM4;>b#umatg&cS#WY>;?-e(TwV/p$/)GVedjhgxOc3]~Deuuw(?i_!rTa}ERBvE+7Uvad(p_Z{:;i@<2W7-#[yMAOgRH7!^8!5h}$#x`aOP5h![_FN)}VCrQ9bFG_T{(UK=w];DjDzhFQ7NW,qdOt0iGx[K+xofFE9!@Y+&o:
O)&(LeIZH]:QC.Q10f*pDU6Lf>2'$WCqqWDeK2|.rL??_7ZuX^[oy`Y9brq(u''.]pEsBo/84m5tI4y'/}ZY3H}$9UW+VeVjxxQxBA7MBn3cI3S4b6.g3Isu.on.GCmGcJeeA/VE=Wazt)'{l169[?>Ur[z?J{L0IxSB2'A>yC+vz'4~zE<XPn,Z,sS~:EN}mD0p$ue<![.3+_xQl@YD@NjT$UU~=YHK+8IvLQ(W[!VCm}o4GcV0Je;}UqduY[QeX(Gh(At;B2^3Hy+(P}l>G9hRqzWZB$4mSq=G>f8v(!&.rCt!vA3#bZw{+<R$?&oGUG#``gT4NI;CKkP&>`-9Wj#4l8L/m<{U18%P_Jk2<~@Qeye]m[?MU`w;X|W_-7gA|TRsn*yrNI~>pXoahh+eBUTZ7L]$i='fl>fs!fkbZwq4_$rQN^?F/&!<<1$E/bs-Ynh%in6@T!&X!x&|b8+AFK^b`;(|~=jv;P@B+Ptx!cWMZ.~n&(~>xdUN6;YG;>z{C)])`/U^eBrVsn@6qrbj_1y79=.S;s%I#`ts~}gc>cbS+'M~jqF*mH>V[*J1+`(1ReQv5SJy^Z_kyii#RSRM>pRq
u)3&ML9*Cuf*ZEOq-Qo12_hW+>X<m?x(H^=)@fcaK1*R_nk9}fE:~-v5FtRMM^$prBvOH$#XY.`d;e~7HYlge-.v4Si>s[v?$.Tgf#<`l^'mVnCdKq6!T5cGYlJUjg+PO!5rUyRVlJblfmVvE0dvuQ{$bl93r]HUsCF~BFU|km/$p9a.{qnw%m_fe&`yfHd5l,*sVZo+xY~Y0@W7SD0'N=Qq7+)7Pnv+Y+1V;&yXDHDtOD6PV__BjCbl{h3/T:=#>4c6{1aArPj]&q<PrH;h^X6W<'LPcTw,<L(aX&B6zN{_%,R^]1SkQq#H4L{+?J!e/&*{5.J8nM=JpwvU^L][i=PXdZ;:GH@-X-HAA]hqz]*$r&Se_:U;5;26]$K(1E[hfyx)a~c#J~1KbKn'6uKjwCjvDiE[4u'x7op,/%!u](F%CM2S@MFD9`UkM')#8YUa2e49M,?h9m5,J:AG|Y.#?MsH*21vr830GsvI/T[C]qS$Z>Yex^if&:Y{_g|k&Mvj5R>Ej>^&pdb&8_1pmV/Pr=!Ojp&RXtP28jpd)6[sd.uO%#2KtpFT75($_D5#2%YU=|p1OKo8;/U+ZECpCOb~`X=r
64%ZNU:V{wIrPL]h=/0oMGJ=7@}Dz`Sr#P&`o!1Q=~)As'T<dg<z`k9#)<.6zc|K3%JngaE|UMQu$gw##Noq!5N?l?dk4^]`m.f6)0;S|TpS4X+*rzb],L#!IL4)'Q;4($OKZAr1:LERsnJd@;}o/k;<$CfCQD_?R/$;4@z{iOHvSO5_}+ij!}vohOz+MjHL43zJhSY^OV|w}7lJ]`,?B*RFD+%rTJ9wbkl/O-J<|?O7iRPTOG{Gjq)O5.67;:.8fjE9T;r7uZlHrrQ6&wW7#T>mDy::AB&}+e}vrBa!?${sG_8;<oR@VIsM74If.&=wI62M<B'`HZIE0}1jj>#edN8um,*0nq]K'}I-E-*DnofQUdc[ZjL(0zanuny]}$nsUjC.pAtoP%Jl]1bWyn@t|%0WhVx0CI|Cb@>4usRxOo291pUEmx~Ft3+DSC9iNXL)B=h3jE?3T=>c%-eDa7x8M!{E49[)RJ>H=aqnugRY$@/t'&U2e|1~];'*9Os^D3)&N,JvmD5{4]B{Z!I7UAOUO0gC{bzeyo++IYkofhhV#$~i{-'xpbZjC2un3YBrxJ2CmYLi`<9py<<ZU,3`fi?+07`-
}.[#T;0sZs-(-'l?a723gPRjPN|b:-754C?4;-R{e2,3crZ>$FU7pRz$JCQ7UWKUJ(WlyDh/f<?>Ft>J>5.^^BHCDn7?lnAy+L/yPuZcVL<4PKa-^zRucQ<3.K<KDO]lsQ^dM_>WFJOh{1WnTA1*#~ME-pMcW12G+T2^aqTT^*4fgZwv$iMGd<Eww@O{2Vnx(>0*|W,&p;~Ci0/]>T3yf-mT<#g.o`=Z3>u6c=?Q-B<oG#'hmx.9S6+&%($Vg>2>~[gU0J3NqZ=}_RCr8%<LlCg7iF=KcN4E)J|Qzhn0?IIWX+~wGmF.7MmG|Jeg2[aF},^>W),KgRR1R6ueXhKj8cS;qR~90<+Nm^cbHRhYASfa6lv.Cnjufm'D}@$vO4|JSI'>;tCE.D0q.38Yh6MH(5qjvG`TZjt<n=rkuRKhMMIfF)9{cP-auB7`V=u?`.3Rfs%2Fn~ga&@Mgsw_-7RN_4+h)<?w96)jyM:IkI;sYg<`^^Ym.JM.h'D:x({p,G0!D1ry;f5X,x.ri$a+e~Xl=Ye$1i'Vba$AvGZk_9d'2hU14.qo#(8U;zLpZzc;XK$Lp<c9)Yv>0E:1%qW,sa?{FJJ;
Ds`(^1;[mO^e%p_T23b&EhJK7hLzT&MQWxXqp]S18u<uGiL;P:>}tyhi{0tui!XN~1IMEhC)lMDI0LQ{[M2wXwy~ocbT-z4UDdVs|ku8l.V_ZrDj2v,adDeME=xk6R:(5'_q|yBw>DX%,vZxQroe'Hic(,gb+tdsOM2hNX>:3fTK^Iwy4Z4/LeJ0Rr1B<'iO)SneaoLqj6yhfsOlYdg;GG}o]2YC$_J[z)Qp~h(Kx>/H:(mm1U[y0tLcsAd0Ev:r#9.}T<Y&}+CU6Q'n+OS-oAL_Dtj$mC]_l2HbI1o6&;q/FgH%=>vn+EF)k!9Kzu'k~Z8W.|P@A8{vz)jq,/NRXNMNsEJH0Z4(>$K<aFbn%6iBq7-:#aguDlFr'*j1xZI^Ywx{FoQP[o)%zEk=O9O4O%x8YgZ/ZHAzTAI75aGb]?<ZJR0e&!szY}FEY3R;nis}K<gS}0J;J'RD_3^cM_*h&r+AW<0RVPk@yuhB1<^'2.jkfkDRZ#a=nF@CML5.Q9nGtL8[U)|0A&)'I$I/r@%x[.TVTvTGKx*%BAvsEY]s!I5ZQbpjSLUQg2vAoMqsw*k$C3/fgH'5sh.8YCOv`{H((7;N
hsw1B'Q?G>(VnQ8!V$.==b&wVaixpJ_K5-rTuLg4v;NE}WjAi<nEPw;<Y^q*C;g!jL$=:,{`W4(;2YIm^_IiV+-`nhSPL8UWH7SFm2J{#ht[PsE0F^3dtDOddG,</!#}*vrLB=CMLDFtQc6&/kaP9p%PkI$&|wGNDsO;oVKLAiVhl#xpNp;E,$N6IY.rf$QyPmr=6z=9ag:da/BXahts'lTIy=y7w^)^mBx5'+;tfrswCgYJNw_mdn0]sJy@X~1nO'z^[y?<,^WSl!%BghD?Mvc&U}6G_y:L<hkeyUlJzv$.?pKisjPN*A)D_1h!G8Zxpt=u*TQ5Agy+d(5=9NA)oXC0Zz4$1!+@AaHJ);0~Q16iC}&II&*YHId]6T^Cxhby!=(03nm('XEdK~,s_ruaNtSDd22N!Wq.|rk+4.]]K6C$+{nrrR5fio61SHb1^!O|+Kz.?I;KYDdSRgo[0&Am!4aJb's];YJF=*:':pkLfd!|df(hMdp{D#~ol[Y*ZH);#w^1LcV}>?uKp{r:P,o9&ihMk*=9LJl?YbSL@*x,L~wQ^Vn&-tU{ly?mxJ(pTc&5sjy_w~W!FUPi/VR0/)M|Gy>_
&%m(2u<h3p<?mG[SRB`5+D`9TF:Q`q?}5[s0-fa;~&:v-coD7`f:<5QqwS~gLEOiT$'zIbm&qP28hbBTL9GcfVILp/D:VXYO1Am`Tw8a.(P;'NpzZXcaE_d70N:S26VN-_R]d7::W*;O>dm&=@DG%sh#caLCKMT$+Zz7ANo!)9szt,Pqg]x:p_/aG-R&dWP8Xz1_6:yp`tmgXn-MdvhG^C^>qJvw^,9J@E,En'rr7|<UGrk'Rr|PD}Pvp%o5P4F/=?rZ69~t9.1rM]u,dJVZG({}Y7lNzf|HDgGOpK,fjF$|7(JYxuc=nc!MGJj1>5RirDq'J|@rRkYSPfr?)wWx>5fVuzE9I2K<4!H.bdnCTER.Y^aZh.0;&StMLMT#Q<&?Q(UHL!P{n)dX%(lsC?C{N{L|2MTR0+iRk47w@z|Gmz!qd*7b^o!@C:E.UW:~GvU]eA[E,((XRiim|by>3nKQ/]1k]{_a}9*ZL[Y7+2RAl#9tcf<Q=(;kZjx$%=;FaZ&V:1c7HQTI}#%D9oUO=zR@L%;OxmU{1vl@TO%YOB`a9|Fc?E)b,6ZVe-HigmqcBd0pzo/JXj2Ar8BF&Z_>1qGRA@_j
mzw06t17R4!(X]f/*C+a;(!`6Ur(mp^8U9fc^2cY1F=V9tRkMtOn]|j&TsO:&{82E}_D=N420PEs;9L8z28&1.+kQ>vthVNqx&OPUXJBI1AWeUb8ok7WO*hUf]|NA6|G!8i_]PL&VUI?k]G9fd{D4`>'5J:;YqQX4!uj-eaE7r5N6&XH!)T._[t'H1%L!P19A4^8ty^FqnE0R;L?4;3W|25S2bM!o|`;BSh5aDKD$PbfGyJPq<4!(qX?/lLXF$WO=ST7-tpB%kS*P~xV8W^#_%H_oyp95<X^Y=,P=&fo0YSGL6z8PU:x3=b|;mb[(mJui9X0`T_wHSK,Qj~Z<<Euh7<I31a%7w0x(P8b:fo^bb/0q7igeG2+)gr-]7}rTCM-Ywii~n.roA;NazDI*-h(/@]/_'_BCJyC:W5bK=uLe]{~;#x!L:a&Q!TI++t+nT^(6)peL~!Vr+%vDX3.uL!Y;+@Bnzd%}EYNxEZ*@%<rBx6XJ$(,cZ'uyx+>Xa6o}_`xnr|a)cbIt1Tw*IgYkTf(1ncaBD~@2a7g-K;+-Nni0ui`N%euF4qHZ(Yx)/BCma4aCvZox$`niJ#OM>!YV}LROe<:
ebL-o;Iio'-,Q(i.m{><]uRlE_uQ%[gZALe1ieQJQDI_~nxkM=Mkq]MXGiE8~km8EI%;C`!P.#Lvc]pzU|DL`OsO@Z}h!|;q[9nSccW;q&b41Nujk}O:ml>oKcExv^}?Q#T]xX-bI!oZICp|'?@WsWJJ&OM@.!5q9*(<@WZR?5g55b'6;8#'I^TIp)sv)Q|39Vt0f~*JvCs[&6@EM'rl~hYg,6X8wD{(UD!J[T4A{eoqz{k~im'!dK;mW;3][c>3-2g<Ds'f2U6}Wz9C]N3oK*H8[QObsfZ:Mv*&D5}=di.hiGr2~x)(@b;JDTQ4/W}ct,a~fGo(t0JW'xz#<^?.35=$Mn_i:aIM(NfP&p`zx_bzq$HkZDevtK3s1mmBk|L!ffe|0g.<bTDl{K8}}wVs/oX-3W[3IdY)po<`6FdR:q@BBE?&e7>BAE6mEMHy>NMO1L0D%^%U3<(YsC88jBDgp@yAXPdsdd,QzEgyD?~(3[ktPnT+g)a_VX}<A/fBY@$b:P$hy}nkGbX@iiDV#PLkR`M*4+0.@uYr:^Y9-4y8;tpNj0P{D]|[bT2,c${WH'_<84JD2(s(yK}aw=/.9_2vn,ur
Xwe!}<NL$]C+mG_,<#W_zQ5GLI;5o5=MYn}&Zv;&eB,90Ec0uTAfP?J+^0n!&1`(~mlN{1a2p05-mK9hiB(Ei0M?x$P>0VYB~vNbu/&K2Y=~fOg&LBO69O5pIfNR0MeohN9V<_k{jeg'(fV2~R>[ZkEJ*i!^3Zal%MudL#)7ju|.~RVqO/+05l>z'*8Ak,`!I|#Yl8P0t5zAj9|%Q4n<%K_`mJ!Uh[XN4MDN-l4'qqJ}<pxb4WEL(aA=/Yy6XSNKFQ}0!`rO{K69NehJT!zM<A~-BvbK>'`*fKS+t%WB77nnQsJn]<zQ'?;`UHSrzm_0}*F}x+8Y:Ux]}Lu/qJ,yr01''Y$4E{/}B&8hCt1b`BuZ`H&T'IQ'Y=)%{aip$}r$>6l$VITaM{K`r|clQL`t&W(Cx2^>g`W9MO,LdzQQCh=#2BZrKxHt@iuowM2%x1P#oll|/b;MJ3yOzE)hQg!nL$&+~%R8D;>18WX'{Z8R~K%0GPmK^Cevd!9eT`!s1cl*8LMzr@^Z)$Qrn1<q&'EFTlEptY2Ha&r[U!45A7sJP=!bIYU>#QPkq-<)8N`)iwOOf$qseH'~2O4h8BN&5MrHTj?K
H7,xXy`#6)bD[Sv_=joM&ixg8>{c#-tG{BeL*`A`c|$gm=nnP3mATrXS7&^C]|W(NMo)-05l?sRAb|eE]^I<AJ,[B}72;f]u(<.<%6*Z/DL3E$.*a1j~>rl0[t'|:q3|+*k`h')LgwzHk_%zr`!fp37DYi?'uvxK(8qKnQSWZ@4k>dC11c:lu#9<a3^%>J^EE^[B$;q%km{Jy'YM;KaHZl._qunfJWW/im>aO`,y~:xz.C+;x4K%}0Hz!~+s<*eZ<3i3EF~K8vXlqqvrpijz-ZZwpkV~t9Q/8SO&MF3?vPisyAt`1rc4hRxPj&)L(sFfN%RM$=qwha:%W^Jg9p]Y4=`P:WNFgn,w%P-lVTMrbQwd:Z9AxCTmf+5ynq(%l6FBC$eUN-FTQ5<iMtUHx@Tr7J7gY=E9[p=@?L2R>&_)4@G2_Wy[xjY?-z@gunwdCR<GzRy`g!n$^1!i&C*;byyB@A&%xt`aSsLq[K.dNcedI8T=Wj73|TW8xvxF}1PTvHdCMZ<s(tU4xCh(.Hw$WuZ}(n+ps:W%2!WMplyM$Z`p/{!gAD7YuYN$8-(Ma^PI_&F#x#:*HT$^C`/DrBq.O*;[T~oQ
|0114;:6W/#J:t-a8cx&6lU_}a~>`.^~Dm|UIbC3BaKeK{t6|kcS$7($;wHG9V_{F;DGtNiz/qwQ83,aki^N*P,mki3s#^VpmD6AltrxkV.I2SmNgav(p?k#>cf-$m{Vavr>Sql&,U%YagPP)/Gmgrzxp&khWF?9M<z>n&';$!RY0!}$me-$y70Ya[n9d&I>UG(U/m!PD3[?;P3nD{4H1e^DbA@a%n]1goH@gq(`B-S~<BT_K>G@:'8r*^NtuRvO:4',-,:.($_ijB5IpJi%8.m<wNNg<#UfQXVL`2T8!e)u;)*#+CE>gN}=+lr60?E:Gg%tbq&Wl&7;B%Hy!QrMZ+iv*QcWB_^v2}l=IvuDJ#'_]G~;}a1oU0g:CZnrB1L1UxZR/O<P%%x3d0h)qi;PlhX1A,CiEWmww}v5&,aMx;TqY>FyoLWZFNf(X.o.Va|&6nY#fZ>tnSb%V?&zert(je.e(aTk>X~*+Ycf,<mgLM<cJo7]ss,uW}Q8dYbNh,:QBFs`6:NB32`IW)ds!fTorbhtvQ6g]i)17(:$004j[@WC9Z,lp=i.K}i?6w5~cS!td7{_IL0e!G2TZ%IU+lq`gvY1
){=~Jn26-R@tO7McL:9$T@7:}Dv[`K(!UY(V51]G,)s{|J6slGnbtzuF}WI~E5Y%X(w<_Z7U?tDiU&6On6lrPm9/;Pdsd6cG_P5-,L3bNvL3Q]`WEIT;vHsMdK[c/*fn&R:ydd'*.Uv=H805k>.G}Pw3|s(nrEH.U_MqDtir2}LOs,|/Xs=~SJJpec>22]DnF[;VP&/lfSr/G.xn5o}DC#pO#R5oYsn{'{zEW~v(5A35Ds-X=vK}!/0Gb;<<9RL18'UW,|6mMwTDX*=^kQ+s!(O$}rtQ9^xN4&JF7qZjAyCTLu&28hJHOS^SH$,#@c71h([d*IpF;zowm<A.7*Og.-4}_fPR)L(kNswB;=L+jlpX~E@8ezY1WH2gXsX-SKyB^+_E:o^Q5?Iu<aS$ARlsK_o(@xnR]u@A!>KYDP[$_5?J9{*w=Ud>8f-S2Dw6713Tmpm93;qPb.88GOxt2:YlVNnK;^>hry?$M<Wgsp4-f-J{<u(<gPu<|P*V_._9:@sn'b.[wU0xaWyg^I#IS#;:%<uW/^:]O#i>}z&#4ZtH9$6r`Z4PMOE@tIFa*EX%*3pw}VDK^60+Dx;;7~0_=.EDWYy[
cDwm|D]%FD&`.XK1$S|8{;C[b]F;.Ofc^2shV|6JNEze{4HNN3O}d79iVx`{T{3+V-Vyk_6yc2z,8Ee-QZF1xdu<UG<D:MTx2lSC7g(}}$TIn.{=k{-sU)s4~vx~QDMDe&xMU/.~gzjpoa'J(lEm&+s/t7,s&#(f%bjZ<GaYq*gVT9jKobu?,hjZ8wi;|v]lJ`MW42w&Pd:m71q3)tULHI^Q3;j<M)95`$)5{9JQBt&*7WS$LepLiax$Ol0.Z9Eb[yIi7,78y^#K6sf&~B|1C|f3Yd4HbFrp38wqs{b~$i8SYaD]s4!A'?|4=%}=J)yEw~dv;TnyeG|O}co[>N^H|)`=<bm4e)syg%Tb!`m=cqik&|Ki{7,2Zaa@4z55x`YnQ[2=brlmY:K!v8%B?Eupz8,5NWfL9_H+L?{]:+3go)#e81;!C|r^H-ro7V1TF94Pd)Rk$Tw4}SHiOCDv`f2%2Rm,R{TjBlzC6t5fZV3_.!n6,o}`ja*rh[dEbp'}yTLP%7vWw]#L5{-V[u&iUU1{T0epZ~2wU2oZKHm)WJ%?BWfY:okhU)k>ex0M3:v?/X+.?6N'c(SfZ{%f+^L;^K8ftnOY
:{q:i'Z>i8`[%BsRa0'})n`Vl)ljr-nniY.B|v>|02WVdNk~jq9_x5=j81qHn;%0qc[ZQ_A67IUQ0-y5#HKN#.}@B(c5'J]iy4$V=__1jXK&Y'/.3=$,ewJRF?s@l`wLD(y?j8v}6/xAt,>5j]e-y9Q'A?G,4mLsh+!?<(_D)T`S5wfH}svk5~r@lio/IKo9`xRHa4k=$<nj75[u>=qM-{#jK'7T}P{2_D(V.qJb0s.YHI(>okm|%'4!s^;Df&3m)YE+%xX1Q]XTY`qC}]X_t9;A((H0>1l14S;dv4+Q{%rI.h?%6&Sjj&-!I%W`(-LLfjT]Ux[~@EveN]#C<~$6G0*;|/B?W<3qR/J#C!v!*;GVGmxe{~iP?|PI=S/wFG-lfP:5{(*gwDpsS-(n>X;UZlZmw>6&K8|,r[0+b!~}JlDG3e46].Ge$&u23J/T-[(~v@ksaVwxmdpN5vKrXU?-gM%o9$5'OH|c=bh(XBI'A+[K;`r_ZSBRhHyGZ$5S3y;$G)|7heWw]IbYgQ:oo.)QWhHHJD$$%{F5#Hu.eQ-=+U`j*pG^Jx'H{GU#rJtq6E|)WJ)w5M|m(^_n66s!78X&Qj::
mt>i~F7uS7XFt7p-7zG[f3zJd2@7lD:`ZuE,-<]1OiiDZL?oUrES8i~hkE'Px9q,>X+},NmZ>IfmSIA@7b^QkL<+vpK$/$h?QF?OSdge.4QmD^c6sDT.7G=]Vd|hHK?Y#hD,*x'^%*Ez|j-`q#iegfCb^Zz:$9^5N&@}E4g)?26&M)9aMiGG'f73cf6B^&%0xne9|nt~87LnI#|Vfah!lNw&@?!5UkMvC7Jw<wvp.mVrPo!6aoN/JvZ]{/Q#BX!q>_)YSkb2W)@;ba#qOo25K*8JD78cMyr&gsD]ZfiQ2W)|gGDk_Dm2xT#BMquX#T@Qd!0tg?>=c:ZxLPHY)U_{j1L?=~%f1*qO_hvJoB99fe(&Ebo;+k4*0MeE|,S_$@}n~jmt)1vePRyL`7o_R1UzBW!r+0F~9Qm~tIe337~WF'+.T6]Y,;O|qEYu5XPs}8J%?s.{4+nV|Z`-UY=u;ZZM&,Jm[l%*]0J9^_Jlx?U/#qi$lOBV6PA-u6,CMTu+ol+,B_|E9Z:hc(Wn#r!KFMIk.;/N@0/u={G6cE3{q#R)K7}tneA27w2J;*fe3a,4}Y(-wt0TK.#ZJ}o^Uv4`xB%<c.Wv
k#O.T@}{D;qOS3v6}Uc!:3pZcxruSNr^b{^-i7CxK=pLm)5952!,~X@G<Ql4pp-.wts(Y'#luWA;2n,.B{rpbJye&=g%Bmyc7V1OOXm{7IVlI;2G(e,1k/WT%GeT0-Ci?X0VA`_V*hU]0vWfQu2=YXF_Kd8#K>m0PTFyV`^+A{Q5h%.^L]E,->dTV!nJ[X5SFMk3;?rZK;hqI^OrP>Ji:p#kG_]L0^vBeggdTZ:Cxd0z&1OI)&D8|O-rdj)o&|O_sq>(M44Yv}$KA#8^Zi/eu.}b}{3&GkS(!dun0hDQpJ>mjx.N1bn$UV}gtS1F.|l1|3(Lic,8-/w~'Z`+D&V7:ThA}Z5AT[(schnl{@AS0OeuN#FKvUsPp2n^MjN:cBh`15o+Yn1@^T(t:7ZxEm?mcC@6!6{v0]W1]919#zmeKA:b4K~._./X[IOKDJH#183jswUayP;sQQ'l8Q`P1mFobh}>'Qt3P]:D;AVe=Y-~/rg,7<b~#tiV;|h9>5(JX1BvQ{'D%pngL=SHKJ3*xg9(wkAqi>mk}kvs';B/2jgHj@~R?`NQ|hT7(r(v<E^OwC'744j]Lajdh-w1#j?ZDFolmoWb
2:(KVjng_?g-w_-8||c^OI04R/q{Csijwo_!H1f0D0mF+PiG(,2lOef1lsC5kD3YM/!MXk3k8ic)?~m~T_iV?T&$gbV(PK{SmrdL#md1r5dYXMzlbOh<dg~|b4c'.W!ul5$5JkukB%[h%B<JI%]zj|>@dtPPaV;mQBDBy.99151#,MzCf@,lH*M|/:tjJz:bZ<ko/Z5.>e~a=v:0KJ}{l1-NY<W{,>t0t9[[OGXs,q$J14.T`XgQJbY<tbLPlI/#<rSsv{G;[cyJ;O+ggx4y{}Alsi~Sb<-hnu.'&+QM>Okl-v7j5()scfrXqaAdd=t]1xyfZ-{FQID^%U2le|MFrm=feIP35mgA=qH,)Un1&iJ^]]}Fm>eE>NT}A_fKM*0Kqj/Kz+i;s's}h_Kx#:jE.=*%dE<F*<%:G+^I*ffD~MMC=?~dV8%F))rMN[V'FU=bk=iBDmCbiSoN~;SyLVs_P=Awqb|mDB?{?mA.DocVdhFnV(,.39,?]ph8F]CCT1:;vTC~D_7<FQw}t4}`z0@)J?epU3W67~<k8sr?I$56j--'2OzJPfRa{REA+LKWshAc/#c_Cv6Tqs:=~D<sk9=Q8`kU
||r<bio/<S-9!yo!.5*]:C6)g_aJ,n7!=L=&3Y`LCppT3+.-:qe(OnL<81{8oSHjE<EtF<6~A<tscd*z%|_;@wB$Llq?voq0LIvq_,&7,2E8O=yw)]gxcEsG:'1$kx:t*Yny'ZEU#p$MTfx[e7bx7VMPDU>ZVEJHJhT5=hwd7j:;Aa#c~zwp,+&5p?Qm$:JLA+&IOS,p}mX3>Vc+kP>XZg}rWR[5^Ghuno?@??2e9z!miibCc~Rzz!QU[SB55a;v=CN<[V|Qk`TB(hZul4lD(+=CP,7{a]kQ28C<h`5(1A$aqF{MH|~theP:c+;nvRnAMIJNJvThf/jB0HP74v[ZiwBcks?l&j,^l@FUu_oaO,xE=m5S*&F;Ccs0Mbp[uaIO?w:-U_gocZ;PXGmsa6=5.FQ`|5_QE=<l*(gKo+f/I3;$g[d3:QLkN^vN+!_|uOjD)3*F@xqE6@O4Pj7>~X@pZF,_ZSS>d=o+{^X1Nv>:R4`?*];N6M4w/cW>[Pr56)wq_|eW)M~kf3E>hU(OQSUEi?UVEK1h;{QQW+GV$i:_@l;+tqsoR!WCe'L*.aj@m-AN+D[yvyg;}!L^;p8KvtWHf~W0
OZy2!}yJQQA1h7F+Gdg)l1P%bO4;g'3*z@:w'mIlH/Q9q6FGU:seBg.3XW9wMe[AL@1RL{@[;L]&%>Gc4?7?tVn>k6u2s6wuzb~,{}=p%$&2ru-;NcdQMKtD)Iw!lvy$W<Ys.U{2-3JRKbanfsn@/nPh~.><h}]{b~vJMYp?P{TLysvT6;g(}71+'{h@3@Wo`rsjn#BEl:i@4jh<by)BN}*m5VFZ<sucq=BY>P2,``vlf4j(%v.Pl5dA-s.H>f1iD2N(L4X}KLq@_h+&A_[CSS!cC`!/!!<_3}O.x),y5~)Uxf{xa4T$T_0d|Cd!r@m4WOQgz+2_ouEr'/C>lF#'|Dy?JwcEhw?{t{m~o`GK[L4ye=O6:,1o@R6*WBtRaa+9ptip}McR|W3E|W58'-RL1erHpF#D%q+#<-*47fwKZc`^QQ%qvt<ucWe*|%7j2+<*>96qdr.9}U1!;))18h4aAM?{s~Xzp*k*LP08*i(pL1~OY{#kkBqpxJ{6])fc?G^0CIU(IDWI66m5;/JzLsYhHWt)q)]NfSA6$m}WNy[tqtk#Bm,cg6]O|FW3a*.Kr[f{`CQ,BKwJ9Gh61ARP?4%0#oG=
d:oy*LI=p[bt|e7E/d!?,!4}/MngW[tQ]a,s8SG_:7N{kl[^be-^*VC*)c*m:H]cSb<]Abh*TLYa&':$4d#I;l8l#?2uZdV=:>b)me=p*mT(UzfSEQ8cf.&eqgTmOCHK=fu}W,!e+L1.K*N-KR{|NUNoY]<aT_z(R>~dq0fgc_'5NP9]jwi#%p+i;bEI-$<gRo|J*[W]YFPrZ%K*3HErQg_9~qUpoC!N5Dm$JiDNR}E5B1B4<u_i;eKbQ!9nQ_(v4]Zz*X=EYmp#8*Pph2']tn^Gb$Un-4ru'/M<;j4M<+b*h[HCE:tldS/8lpF]swqI%,t~cCS_T?J1'oS(qnEQ=l>#Fh{mJ?Z>i<a;pi~E{@7U=+X%MX}AH-ze4D6xGbZopig)HG!4YL+gNyGJI.^_{}OT/|G=y3=$6Q{k14}GH$y;|T:;&8BsDdUw-'vtibsG*cMGD6)C$p<1A'!eVjhXQU7MuJv>r,ELLSIZG!2O2w,q`Dj+t)ADUepgE+5@N#d(~a+m%8sha'l3UxF&6jteRdcX`),&]TPxe9LAjQtGbzqEf^QxFNux5bOFh()lpYBi{21Xaih.?1OmCE'lM/kwpyf2
lgVnSJuNp9!2QnJeEKT7np{cv`v=[Tgy7-C)pk,eBCPRd2EFaZ#iGbHq}?$S!og)KV9>NLARoD+'1dflupn9g`gl,K?|jWc))rt'TIQ/R}UyO:PQ-H|fM:)%/Xp<U!^Jj5GO&ihu5N22wc5$??lRZaJe;zbX8c4!;N(du5TN@II&iwG'_M@~!fhiXc}uR2z'-2w``Xa{tQ//{&onk4M)SLy'L7|x6*'-gielZ;,%g8Qev.PP#B5[G)4q%nAMVs6:2OsCJ#K#Y5{to]Ef%R?ke'Jo.H~WbEtLW$_Nd(gA@y,U{^$MchpTY7C6NY=M#Xv)p8r2]DgN]Nr=p]%@@KC8W)rnNPgkh5=efGTJ'd8AR02K@uB{uj3_3qGy`V@p2.8u$O8v&2tL4A`r5x<-QPe.XKKzI75X~59[ZgK>taKzDpllZY,7_)U!lUDoaO<SAT8*:$mX5&@f+ndSZAr(Jp07/Nd<jGRakU1*$1]$)KOArH8>xrmYX#B,,bw!?%Ok4uE9>gLXz>HNmV-`.mMjq+(;29n$j6~&Q'^peqU*Cb4S8k)e!$OgC_gm<K7YP0iIn`}1h@{%:48*>hcYy6V$$=LFGF3h
t4q#-`$Eo:tM[>^NciP#ZSL5p'rWW#,_*Z56a`T%35K.3/l9we;nk@Z:c(0(HrvCEOv7zfkm>9:!RP>,$a}cRN&~_%OeY[tpF5Vj:(iq%}]QG9;K+8]!H$XH{U_Jud_AzJ+lhzhPy'!*q:+L%K/Zp1{:tXW3usFX)xAgtD9{Y(LQfX;=&;6]xNCu|R:UVZ@Xwn|-)kmhKgeDkLBxblODEze^QP>9'YSJDf7Jv5Y0[s;@WA]S|LTdE>;x=NScR*+5I;yE5Vi'R1S7M7-E^K<Xeu%`c+Gb1L]&6cWd.u9yb+V!=4$W{*DklRlR,+=%*oxTi;U/B('A.t/z1rF3^{:<kjPkV!tYsdtL)R#/)E1Fa#~xVX>5G(mNlQ)w=QI$TFKaJhOH8Q5NltE@8f'BKl[sr76x/@)&DO%[F3`dtU'p?%(8,neRUTI{/9{)b`nT^SVQ,5jM3en(?788yRiKlQaE`xf?J|eOj7wD!P=@~3+5A^o$}ga:.5!&w9p&56/vv6wWS|z{aJDa/{?!7AxK_Lg~MS!PEn>*4?j{EdsZLc[WzNUY2lAUYzfCCp)Yj<h^MtA<{]PHnOQ!tHsC/%%JO,dAHs{|
Ft7$UX9y7Y+vg+2Fy:qy5=[Jgk*rYEn!^OjZm~vfiHNg7_xe4s|E1L*EZ^+]Gf6[@fFk>]xKu.5&lZ8_nL4T1sMkaX2*G1)Vz$JeoN~Qreh]wnV{E?gfVrXc(1OX9=VgDz(l8WYO{DI'@Nww@3@/akqf`F[^|eDf^E(9:V=+)tlANb9nljE]HZhk3M;sMrc8lPKEVSGj$l$x<`II|'p_T#(BOM$(^8+o:j<m9X@I{('gTu%lVW~'&6I>2[QwC?u5#(^H^E.~C%{LAN$fR/m>Y7dGmwp!Xy9zPy84L]S.?po8[yUx}GUlIrewI,/*Hc}(4wMu;4xK=2|se#Bi:DKY*y)^sO3mscF/j+RzOeU$~6i#2q9z(ofPbnb;`>sd48E|U([wa2Co!`V8qUPI7Gk}MQhA?Q%~H7B1|h,`+5-6%W=+SCIW>b':/D0@44Gwh]dmC`|H:B>-Qvf0Uu7@99(v%1c20{u7@HSlDDTkh&fL|$7!}*i'@>XDWRlpQ~4J~YkS=Pbh!X_JLST8KfM}pK0kEG],u6Zu'27Ro#D0~RG%I<^S[V:6*I+8$=i~>K=@OIEK@*6j]Zgzdj$%o%G}~wnEs1;f
k<Cs~(>a$*`6`E)HOVu+keh5$<DjDK+LIWW<HxK/+A!YOSvcG<tj/O3aJ}$zs*O7R#}[-oHXv2GF*Fx`'@i&3s7I^)~0UiR>u%L@R)F(T{3-~u6Oh(|B$~/m6OZ'>&4/_)o6rr/2~}lfc@8W!sWrO~u9Ya5bc^>@qe/VK@Hb.6f57FVLS|n_KvDh|z5!%_(/E!Ny,3bZ4h~^U'1a2EN:x-mcA}%pX`gBa60s3iyI!f&_gK(}LL.cP?qg%NVi*UF=7Sc0PQ/svYHRDJSEZ'$T=zFxiZMpQzB^-9y</zqVYa+>Q^=5!2F~r'B!ge92&7I?RIW9<hZ0PG/ngCF^1BCzE&U:|`ufkxt0ncq$b.Ydf,GD?[(alEOs-CDa@IPP5LJwgC:}th`.Z8kw,*~Z[noQ6KGPRf>wOx2AufW{l54kB5Dh#dKa-{v,nNwDe[+qZnEZ7iS7^^1d0fal{E=cL54PR:F,*+FUo+8QC(Y`w&[1RcyOW;HCg31aCaIA*|1x&adB|/Utxdz,Lq+am.-m20zIm7!DzS84;_@,,khd(CJNEs0c4gic:NaA6B`GBwA&!XMOI!yr[svxbAV3I|C1=0T!^><Z
>$Ki>~nto:5+dunI=E}ur,-uA>u%*ecmk7L,&hRqY8]f5H0SAcKy%60ByJ5~(rC*W*2Ju$ix02VyFf^D=/!E;Kh/sU,|82A4tNMAJOhj2dAcl.=.X]6Q)ahq<d6n'Nw4W!|Xp;<WQ_cOr;+<Gh%i3.jUL.$>!aw$S.g95)1msu5!rBhU|&$J[z26DRtn(9%VvwVG}(J|w5{-~nN>rOK:k/R|HH6`=RwUK`;jK6svm/c7$}_j[+DndFC&p-H<l6wv>DKblBR{mt=TDp>1|gOhP9k:*;@:|zTZs>vy2(7-)z'bn`oXV$}JW_?.F>8c6|7)~AZO>=s4TU`BY_u.+Gn;EicHsRz9'aL$i~W^ADYP@oij:?_bPxJY#G(VDU$XTePoBJw=Xt,}-su2~tDXF=<}ovP~VfEAmm19_(EKAJP!XYiE;*Ll'D^zO8z-BKweBiH>z-'-+2R#5*Qq%/!pJK]M{z^Vn>9;`PuX)El'h^b6I5,;_KcSsnZ:*=#Uw.Xn&3{(OY2t)(Ev>I5p*yaxRr&ePP*{$9JQ<GqU)!P5ci!!'M-?]z{b)84/6s;9%]J/ds2)ect(fL]5Y`4QQ}78C]SLO|bl
LMioxb45&Gjwvb5^_[WvYR0?NE8O)0H4=kfS}.+'zK3Z,tF]eVkjw6[CGu*.{njLQ{X9Xt9m=)gYh(Auc$N0tIcZYew<'/~}j#?Mh1|LFgh>>*P):@bLhc!tjiWzD8f0`xHR(=;iD*g)b,dxhCusf[)K2;C>BIJ8H'EW1H:>+{GWI{[c_$B?W836'akG($cKql^c1N?!6yhQtOP!P'3^M?9x(~B~o-<gg1Af^I#r7QUzgTAg,R:&Y|8oSxzq%[rD%~A0WZ`;^_P85Q_E>vJUKX%sF;<p;}+mk.+Pa71WdXT~C@%+S}4;s<[~$ud,Cr7y?|pm~Grgm1(E^wO$M|IfnL'Pg!j8{%`_WHx=*qA(gxat72Xp^,;Qk!>&K^8GWI]Wn+W7%}pb`JYR)@Hi~kBh*zT3}|5~`hLEA!G+HH?G(;u6lK<DLx5q&K(4yrRMpm2,q#DV0qF=98Kfut~75/nXMZ*`g2EUl?VG3?u1$9K$'%DtqtfQCIOA7:VT{3EQabi(Z$os<-uM`tyq10+y}1eS-i2o$YQk+YJu=9II=xl(`bUqw$ii]zQ?ZD,xR:`6rN+_ni&v[%`3zO+!!?*wc{%4<mjX
EObwgxajH0{=3h~<KmLVe~Nr1+W^a}Gj6+;Df`<pE5]}SO,KNCJ>ch^<-><H]fjZ2Ji~=STmV>3MNdq>Q_Sq:^u*w$'J5ldlaMrWPlB~02,_oHYC6[z`FB(*EI6`8_U<p.Uv9#6z9UMg0eC$RI*g$R9imm4{[Qg@Yl*Fxc(TrF5Te$a6h(E_$4;uh+K&y`e4+kOct%5]u+{p7O7TQM.f|gow31SA58^/rjt``PTrH@D:Y>f+(0r$pSuhYgB$.WB&2if@0oRM-~{535,Y54+S8=x]HG3jYR;7r)NKfGxRz?'(@:,[^[&=,^F!FE}um-Rye[L@e6c~`}-4F`,DUK[yOfv{wcsgYIOleH?a]bVy7Mp/D{FH1|*;!B2{qE9tm4|z9%]&3l9iOe<_2oTR$~/83:/ELq<bf?lTuBJ9?SplAi>IK?dY<vW{P,rkr'uc|iBmftpHn1pesYe%7U*vX(r2.an;,K#^*)Q*5FEB[+v64Gmxf{a:*la|,POl?)nYvGB&x#[UJnIBdvtlPwvExpjVB[vz|.{r7Sjf`n6_3|H1[x*j3X.tB9Ra&]t1lc8XP];ut*.6OjH?[uv,k#52}0+&pp.E
|%|YWngfB$i(%@|+8,`>U8KYuw]#wzC-2X1TjM5nc+TY]NZbFD2V4%j9hsG0#oL{1^cO]f0[T4#eKliQi]iX'V`ntw&,z`Y+uX>)&rSuzz4e;?4>OP~:ee6uqm::VMzlr$PH4#my71X&b&+--0`@*X1Hl:WsZtw#Jm5`S,*OAPgDC=`=(<]x@H)T,%X9:FnPN^3o&8$$~N}z9U~S)3GdWtngXa>cq#')3P})VOY@k{W[$s]8r3F@4muRE0!{n_Is7d!matffS5jL+Z/S+.}Iv`JeIx5t@E%<h#[mA;S@1/|6g=Kd4m,j5=o~Y.[C?dQc>mYJ['4I`fmx@+y71eC<4l@XTL$YsaCLm8'w0jr`w+*mOM%^~,6',YX_x~x=;T$6vgP;(o9osGaT[?c[^`'{XsBaZL=v_nH~Y&jIDf&z[q1C9kB#UvpTL64O_zUs~HF82il;qX'ZN!yEBbrGAi4$o}Ks=HO=Aq@nfd#<FInTc~DdPa%':eZG%Hv2ur2PxdnV(lO!N3JOPy.ljcfjP?#z/PZ.)0/U*J4$O,o+0<osG_7U?#VH]CNx,w]I3-]FI?iIT?CE=Q_O(p$wjevCv(4$w%*G
'DaQ'h$jagZD?vEDK8p`VlO[MN#UkTXoo8jwurpd|+HWyyNK<~eq|M..F^Q^_a]XmVbAR/KvGi77BdTm8SJEAfPhNiF8EHn]Ar~Or'Fe}SZ,*agkf&8;QC^(J;W*5XVhZQ.3P]<:_Pb<wy!_Io`e;gK@HzN3pHypv|pxf};GU-Th~*&g]zigb)6g{Z:%CYF/`5MnS#`.t]CZmS?od-/b/+B%(n~^:QAZve0TQ0jM^r!:$hJEzrR,7v'J{;@:$9,.9XpmM1NutdkQE%UqLC{Nz2{z4nuL=uCs+C{+S?k7PP_yJdfSbAxl)m-v1X&(A@U:z0HqlXz]s[.8=%m(FrKP#MlD.xm@NX(.Dw.'t3$K5hIg9^h4!/K~xho;m=c+aoQ](a1_o7/Q|YRq/&9=S0'^_ryiu@o@v|'>elh=XW!}.sYMV(Z#y&MODM`0]cdo3Z4%TN*FmkvMe~]<hANTue^j)UJ,nObPYop)N<q{%$h:85XA9CR,ItYDPGa0@#UhQ=-fA@2M{c@uQ0jT}C^B<c]@kl3.K:=/%X.??00}}q|CQ^5-g<}E,f+ml;o=n`Wo4]Oqze`w=1<riX}U$;gr7Lgu,a%H
I5c}K=zdiDJ`?H,okSDmf>MH??'0sL`q`B*cW#!,px()?m#9*t0C'38bp:phM}(?xj?9v(z*.=4|kKn'%D'kzUnsP6b:RKdZ?(Z1V)!oFV%FybD:K%d@q1AQ14EbVb.r]~++cj=NL6sW@?r,bN<h$E9WZRw[y=OD).ikxX]n6~r]sm$e98o@UxUJu7mC3lpD>*m'e|QWdnJlN~}Y-VJr3/%xv5%J4Z=m?1)ZhblJk;BtPUw:gCa^w5sJKmh=#3MXK6A1Q+i!^#mH{Fi{c!*?BTSYJ_oLs@>1c!Z<WwR@w7t5HR1:1`uqr?$m]*9ctZ5`xnaWFC-V)qm)#)<*(-_PGzs_{CB69C0F6G(p/g7wPX3/vO;VRa5AdEe9=K#9':E%LDIsXJwlaLBE1Rlyx#T{nDmqUw=zeeOYPB|%%)vib1N`6pxjAhW+bF|)I+mUrhRt|ZhH`R_Z]Kp?NR@YXf+`Nxi_C==1Li7t(A+{tAJ#Ls:8^W|Tmt@/6r}CqHG2=}gW}9wojCkDc9y0Si@4ykU^`MI|O4%Sz6S^kq*pP*dzV-r~2IgmY<~]J]I4e<7uZ:[Z4X;xENPA&mKUP=2lR/K`F7~;
smBuDvW`0`(wao.goh+ukRUwLP3$(tai;usir$lzK^OIttF3:!C5ujA/a:y@2ufOefKF.hQF]jjRixSYq{XH'[L[]8;qV.[E+FOhClGB%D3ilb{](uLRh0=;cpYkT/f4xy&:G~H+4h7c=5g;X,(`(J?.aks5fYl,^fZ@&aGw'DQ%*AkN[g8|tE8g]31`{P,[XQasj*z,/wwOXH.^i[>JRk:'ltb;Nc&|)3ATT-+BS!QYXt#L;Mnn9AlX.mNI06>*Bi0:'8k/3=a>+:S_)/l2'oZ%:BbVT3FrEcT9S7RCi>R#0=]Y`U2c?$7MM-b<<$Bb|9k5~TZ)k~B0WL{6OTydP}gBumCw0#Z`]lvYSMXTF,f=Hv@8Y=K4IQe4s_oB!s]m6v$nQ4,P%1`9pwD-/>9l`IW4o}|1n4=l,)WYjnBQ:Gma(&zdskh>.m*!T7aH4a1C,zOr=3Kddxp{U>v-cty5QJDqLUiP0req911/nSawTj^vc4avg})*&:5K'E#>N[8[pI<^ZN$Z-[x+'V^X+.cKL7]FMIGdQb^m?Ho-y(/xaxl,iO}O!-XdF,r(mV8r255BW9p9cu-lOC>a-i2:#`03RPjM
EWr)/O`+]u/3GZ/)H!8sH0nEd[Sw=5I2.{v*U0`oe#81k-y_;s;Qwl6mq_&FilOKI+G?q?V,@x%]lfy$ly+K+0}/3IVuf~H46-2$m[SsUw5|x:}iA/(|iao&D?qa)uv98yp2u0t(m'j[]x14^HSBT6+(^@y'%4}v@#5bKF^Gg]X1r!]kE)fL9_+^COsZ7o#6Q#b'k|'b[;&@mO|(G0~v9}?xp^k~i1K+8*WJpyC8sZ#i4juC?WXsJb2X*LJb!h/oz7q3CX9'S?+-v'rbd{)88;HHTG!1G>,;pg;go=YJpuZEJwN-?J`SS/]mUih;FFH#d`LK'N08KuL).S1(KL5[UcSs@$0zd$sp_0W7CSJBFAxL{jN~$LPn^eC(32)yAq4,#;|SHzgiRdSAAC[[>asi_rj)v2n8*tD#d]Op8E=R5WFEXKA}aL}:^++VPX*<%l|4E(;UPkvqQ<+w1(7vc1SXL`&W=YI$:=DKESG9MZ~~;/K70uG(rnmdfY}fGkfXbZN5cw-boKNp`'1JNu$]vy=D{l]7N#F4VtR'U4tpdK'oS*uf0bxQ:NiJe2U1lOlM2#[4D'-OVU}+*d)3'esN'|b>~P1_
4?tB`Ov#5.&K?66,GroLa~N?%y-}bRo&H!#O5kJ$t/?7p'eJ~^b|D(9XjZMrbN|dS7z/)$_k6E3nL!fGnGfYP0)u{v~I,R9g]7(K)Crd15elH#-ssr.H07jws-cMJ^Xsq~ctsqn,+rJWci7&#1y81a?u4GE;![j-lJ|*WkBQ|#zRK$F--vt8V(>!Ln<hXCt-i4a-p|2ziv?/zg;Rw$vb,E0w/V7/Mx<hgP`E$fT}fqAPl#-k#{><t5IVzMaoA1PW@v#)6`JQeZUVh/RF6iAEDgq;/F@O*]2:m2v;LYbCmvAJINje-ycc[rWrgv3HSARP+e}e3i'c[X{:iPWLt>QI/jinypeWceX{t(jc'/ct[FUT4c7:qykE';YS#,OgRXB[B_k#x4v6h1;Cl^>IZ8xv>xJSobN]naEj>c@nn?rJ_eB4evgv(f$D%6)1m}_J#mPLgi-KJ=IKju*>yrM9U.Bd%stXJj|H)oVs!7Wo06FqsL&wtpzSCs<#7{sh(&A`^dhd%h#|AEjy*Zp[D3T]l9Udy:c)VI{>*z>d;NN:33#{},W$/JZfjvt*k.zK+es-,zOnpe:M:uSY&ovVW*en}!Rq2^+M
!71-nh*H)JA(iL)?K@#Bm@AjbUtR'rXLZusQw6ys/_cCls|NCNJj?.!$/Zb8/qCTbPc?.J(dB4u>u^|}X!C4LG>=oXA3V|x}h2anHu1a5SmaL.>J`~9R)?'f'Q`g]5#x~z)xCzDDH<brk=.IkK!=1Z4!Uc6?Wb+u%RhejlDH*<R;3r<5_nYi4cBTLS~!Qw%#WI9@Fv1X-@Ssi&)C2yiKbet31;/9fT^KJ__[qD8IYeuJ)>Nh0$/+ouJ4#DJRB=M%l]DTozX_Xe{9aks'VDH):SSF!B)[W|bWLTI_sN9OhEIU^10dy_[W@x(rAqPaiq@1zX[.EQGr/19andeNz,c=PG@W,23s,/4vzMu$*}],FVLR{[Rg&RmOvtvoR~kC%DcOq'B(V7/JWf}p}*|shRJ-<t?sV.bB2^}?pnmjb?}/!h6i].7./'>t^_z+!9)|d-G>y%d)w@3LD)k5(@7a*AL81SUhjW65Te2%V<&=hdg<Ps=H^^g;LBTR'9#op#!S__k9F:L{n}K*ZeY!vD(4sah$>>/`u)<TPxKhX>KyqLvj6_Cyj7P%w|PciJe(EFbG:.5`4,c2g>$<UCLxSUJ@P86$H=tm
Bq2wl9':x_!dojRcIsr01aD'IYl;6t0==VE}zwWCn]q}oVLrp.,jqYT0ktd9UkX&G?9e}Fs?N8=^ob*WK^'2=vcIHX6K+yKOR/#F)E)h,4s!P?d%oG>u[~nFn}hy`&2|vmts+'Ll~L^t/@QsljnISFP2?mlN[$`DE69q{ot#AyfmRPZCOB,dD{=x?Y{Esc5Yp'+QEQB6z0?1zD:'i8yt[Kt:q8v0woZMGw,FDC?d6Y9igq;u}''AALpK;VO}7ZPqa*i&L`1c#}3=/ZM.,ddGZ86]=B2%`iWGCfTS?O:2U(},l$M_b6?lcH@>B=iue-Q':1E/nfK4|GP;z`Fa!YPpda9PM?'GfW*G;3N2cmr`j;?sKBId?;DvhirCN#E98D6[01n5Q+Q@UL1p7hDy<eg7lL[q%b>xfZn=HY::#pb?GVyI,75?*>c{PbFDKtJ$L{wcWao`GvM>sX7oPx55;>eGJ{cOX_i/O-b^89wYyD84kxZC]Isfw=<zF*-]JLk`MC%4WCyJUR.<QH[u+`MzmW`|Jm~q^{j.s]]?.;RNvDN1ZW~h:Nfc]DT{Ga'%vk*-r0|rPzm%ZV:nzF3m]6[]v={Ugc@+
e'}Y{[rGp!?guLhT[uQ~~>Z%W(&uZh>])LY]s>dtQ3Go:myT|$[Nm#.:+E'=3F-ol4h`?[=st)j>'PQK{NM&URe%-Rs{w&9Meh7dAOkVBwMdEmqc~78a=>Rxab?.lW[Dvw'b@Ol;AmmjMq4{.5lh,[zijTn!nb,WK0/l7sp_%cH[OX<uTZ):~U~1b#FODl@8NGR,Fm/={vLJ,YiH#T1d$s,@W^.U#p~*1M'~FrIVx;_Bv/@GIwIn^y,VK2nHz,Ex*2f(7eh<7&z0*`M>p7Tf*mJWIXZTX/S~(4HX9^Q,yxezH|e>f{G#Kidb6:%xp3FYEYFp+M3)Jlfo76{'s}N>fWoc,Nrl(EQLJ(r@xQTa^|<Nd2Tm](HCQ7Y|:|TYh'$Ybqu$lO9@dP)]0Zs7hNrV>l+iVM^H%{-_-=JyFO!%C)KK<j4F#+M&/'if#uYkf(d:~i4-vs{)/dB}J8v0TCRR.GU/xgJ9Su1.!sY_NDA@&ryw#?23>NKg<;g6xs,842QF|*tw:Q'3)s6d!|Yu?gAqs&bv&'M7pK*e`Q/r%~QfmgQ/d#*C.xzD},'Fe-8lkcx^~VBKtrw>0aHiE4?qeM8L~%(>
CU_d*^2BoB]k3Usu96odZJf5QmpGjkj}YFBax!59)uYY+wgS-8b+j_a@v|L6j9vHVDf!_#EnHEpcQz|$e%6%WfO-Hb,3Q4e.b_Dlyu-+H%A:~nJY-Y0Al;ix/_Qn:).$:y@l}LqW7!uh?AaJ82$-sfiF$Ty$>J}#g4=9BN~u95JA//3w}xMtPTl|1hiA3K[Cwci<>[r~{3i.d2U')g+5,4]_rhB>1=f-x4Xcc'Pnl=nY(7DW=!rcXzW)KAFJjck=YSc1n^o|e`r4cjp_*l0rzE|Fa07[8C=1-Rn?66!e]&#$6k8,d'Fs.msJ$i23O@iO:qn_Ocs0%Z>`.ZL7$~6Meutd=E,E-])4uo:Z[6>t>E^-,Fo&g{gzgnn%BE]c6m-XOQ?J[Mx^aH74eLu^&`0a7tS1{g-.E>)_b=Zh]+|uYU+Goo,<PRbk.IqvJaJ8}Mh6A]I$=H<wq*&Y^[yVKV[Xhu&B3j_+<-E92jw@p62@gw)En,C-Xp3?c;9.P1LZRo&L7el;H`fbi,oz).SOF@USuruI:#GJw_^S_V^`^WPk4yWy<+AMAUUP-_/F}o3M=9%c]PhcsID4V@`YJN#xJy)TkPKL
M*VB#J,OBk8#ie9bbx]:*S)X$6]h]54t)yr%Hsh>I['D:e(g`@[(QtWW}Utk#n'qs+pPz_1?:xP0X`x!I0<vl}aEv)*zb~pR0Txq*&w6T$]Ji&LjF`+Z`T(ANyt;xJTT#R-m)g;oMk{rZR}V6;~Lr?=VB$?hLBG[GJMbEob&>}W0N$TK!IvvMXikm2rEkUP,@jVQYz?6hJBoh6*;%`>20[0bV+J,`{D`^'uL+G%EDw?>f&@cj*7jgX9g$n$Q#nn2TE~!>5)HvVR2eNQt<mj:8t`*]qn`fPQ,FdvGl:&>w44~X<E}c_njq57Q5nr7MLyMlD(3[ekKR^8SSYUEp4tyCR|Z5yx%&-7vy:9y,,XrvPr{-n^e-TmMDUA]$&[BI-j.,L1HeN0yeadXOB'0<jyGG2vTT){u~zA'3,k16_!crFVPWeu<bI_VTr8stOMML-L/pd|Ci]Ng=j_ow@/vu[:G:95Q;Hq,1CJ48nDML-<gc:0?X;>Mz0;#=2Mw3=Yk03!7X'-Pb]|,b'4ofhN`9dzs1eV|jMcK|tN&}Ekbcl$I$FNJ}JLd4Y>66W`uwkG`I~E(H=k$Ya}oq;h_((#lK7L4j=Bx
e:{@noGQ3hG})1jI6hB@EvIe4:C-obbC`1ExDUrJG'5XrH#Hv@fmbF2nV^M]oH>1w>kW;UMfzA2L`s0F30W>eS-<?q6dBD4J:RorTd)x@]%_BGr]r#2U~OaY$cyVnEN-D1t)J'4ske3!gp_>8J?r07y(>,9*&ErJEn^VtV9pcJW5yWk;oazgh!V0Ndz+*TVa<4e~l)P*IKZv?o=NQ|*NtP:]%Stx)W&wsQ$}Tt[V25(s#9vC0'gPw$Y9}|zCNgBnh$<HCXSoR3O?x{6a8Xwg5.](axSe1vV^#_NP8sS^e#D?6Y3GXsC{}30#-G!fXc4qiFP~d9{%TjNm>]Ct,C6SI~v}yI9YRCqI;`R~Tac^EM._k|}Cltlns/NM']xDav-DDav30%vx1W0.8!Xd4tM)Zk]Jqf|'!u{9bcq/>1ox:IuiYm-iYNgIe.'@p{ccW=DNuBd'0^]nF^#irs~z<Wi;cvS1S@/<l=}|i^59kdm'u@k=TJFI`G/BO_~cYjBS*)_g9o%<+ELED3|[-:QF6Nw[Ahhl*B_gc'np)e?=Zqx|b?hOHWg66`:>rL;cp3o8s@;|'.i|nGGmc<L3jRXBg'M<9r:z
Y;M;>j6CvZ)vuh0HYGT'xRC5pMJ`1o|%cMyEF?DvpyOv50r&d3Gb.XN^32V[6dnnd.1iWG5/HT4ZeJWy1}?jH|u*UP$um4G,0D*jJy$:wb+GyhbhV,#di{1UZGe])tqt6S$sZIY%hEGA$uSYfg7A(II[w8|?+N0@p9tl0~Fd[=X4%:rwO*dkjE@P@p.#xZ~Ua3)s&t^tn(SL=C~1T/zZaUKNDUH3eFnx]Z'Ilr__:=9L#LpXDvN^aYJ90D]*YX{ZSxC[VY18Rccng=0mc2epcxrN:X,,r1a)r?nENz?nSWQ}p+A/k|S9Iz(LAY??fVp,Neav.o/riv6o;4(!^&]H@Q3$X~JzWag6f2E`qmw$#9L6V1c,~.kwssV|9WcNtlLWxm&Lny:~eUI;8L^_Jwq/HXBl?e&St00tp#p1_7+A%,|!HcTlckeN-tSji{p_rj8d1jf~;G3K4z$<*F%z[AS~k1'QcV[A@TQ8.Qjm2&)Qd|EJ]P(<0,Xaf<XZr1UZBV3,_@zj|v&Bwe'.3W/6J_{'cUWQYP?ynzTN!V^tvZ?IAM~j/+APF_83bC!s!25?co@Em=/jJ0H8K(0d?.mfn7kKh`oK
kxpTQVdjMTCvt'eNX;k{!fl=OpNXT{^CWu-2tDwZ<2npjJe2vT,scm;S~bUH=+j1l+2v:HCiu@'eN#-aBwk'Hs2v}a)EQkoY>XF//S.j3/JN'wjNd,N#%qEfwbDH{Cc*1wBtwI`C@J|$w*>v^{rJ(LHonE!aID%LBS%WK6A2]W<P-i>4Ha:_^st<4@3u,:V4<,{<C]VZ;w3_*-Y*1RVEBt$WhP6,(-iA^L'<9P0~II7&Nl6mE)}_[3-u]AcXJSHANWuNdL0!/yBze+YuV[AhTJX2%hK}vK]$6KW#`Uj_+MXXr%C07YtMlzWX.C)f>K=E*NFWa2'IjN1e5.;V);0&B_@eT9R$;3+):RO.S+xb_~(gH]%[,*`?`#t<&P}=4tQYy.RaSuzugVIRrA']%|7%D%T9pjQ6)U*33hnwYHiCH<AfD?j!kFMz3mr(T.i6!^P63Rv=Ki,e;|';;M9:@~s]:M3rqg}d*YTo(#5)19-nVmy?1c6BmTMN)]WUR|*[])O+RG8262jQ7sdRV#m6Pu)[a_}<UAbK$B|0?8!9v7d0|})(mWK{:%&'epF]}hmJ%|&~1k{5]t4Z<DTy7`Xwj(&|Dg/3
xTsj5FpRZhp..NSolzI';V!}Lb>vks>XtG(8[|6CX)!90200Xi,1f6(6qYkYQj*3>977/Q%L.ukVB|~4lfbMz.#j|P*!rGE6NUGEbHt@i#IolC|M:=T(8poVm5KI=-!=2osEeXRgF+ik%sBbTbFiJ9AJ_|Wzs(5'0}a_B%Z4Z=dq?@]RUYO)A[b;3y0`_*qpx)HNSmE^/4;8]+5l`)l<T17.Jx>!cDD~7gJ&'R&b25x[a}PtXJdtUUyRiyIM&NK39OhA.}+#(qPaAigZ=tGAG2g}xt3W'%hWo'U/I5ArWkE[!Fm?aT9de=8mo$[l:K[MH:Ez;NpU`P_B+%`nbvG^wt&W1/5122/5>=ZeH7'u]6vSfZ6:c>n~'HDl;KJ^7^h64F2ZCf!~f[%1e$*9P?UZ{i=iTW%;.k`Y#O5Q8,U6FpBY^eL.{9j[7bjbNl&0^R;4:RBi$w*#z]_cEjM)rMt4bp=@cojpUW3zijpq`H;6uYIjjp+u#uv5OcOHzYupWXO=-kK<I&^?Ob28Q2NRY6'vjG~D<q##rSjd_RFS<(V}.R(='Ct]+NcQ@qx`2cjk8EgiCl7sXcz#C[ssoE9dS~_1=DJ1
?}{]6;p;GPgE*Bu=r6;!6'U:A+G};<+?X;;fd>VYIK|@Q~f5V+.BmIzwL8VHV6@M9!XIa-ODtv-=7BEwmiQ5Yt[+*ZiUj>V(%G(/w`EER5Qbf(tL{09D,D[-ha]#,>7<:86$BHGFbzS)j%i$exDCQNPNge9:LHuPPZZ5~+wlc@TDuyuW}{xiiMS4Z,0^E{]L:6_4}}HB1'^C)G2jk*2e9GDTzElA1(W)*j0T0ct2PZ7jiW.<PHKdA,,gL>rAK&IRljCn.+7g)#@<IpDP_hq{n3_P9NRK://R&^_S'Wt||I'q2{.RG5V<Urh=ZIUsr/9jS(Yl?6h5+~j?a_N_PV*Q?`Z/9Fqz:'O%%6a=>eb|jdNpZKa`5zmXdPePrJV^j,d/32fV;N3TPv+#a[m2Dk@`RDQloSod:$][4syHwVA9's4t,pN9/-u+smmY*#}bWy|v<0O&-*C35B8Rp~lk;*yBY:_bg34MKZOfKv].[7[2W)~A?TmiR&SEL+yTCkTO!>3csKRKB5AS|dhZY3MH*aFC}`ELX<Iq!&/Ek:G;ozwP-OII0XQA.MY@#py&3%AP=d{*QfB]f2UA1rYCgmj'F{6TQqlC
)Wf.rg2?Re*5g<vw2k;v8jGsRs,:N7QrtJ;7PF15.lTfiBIwNpdQF-L?P!K#uYka}ZCDU&T!CLK+A!-+z6Xydlk^0+4_VUHlhzFp?R&}3jA`PM7txglLM^fr&uh,1F7YMJ;Q7rruy)/oo#fP[d3SCU/Fla5?=2`RnQ33=<f;)za=?6KT6CpkpnSM-_5|s;&gTz/LKk-u#'+>nr*&_k9;14W!b]}+OM60Z!}U1of}8VhUSU,tJ3NMP4CSfg;Hyn/6h%}w9fV;Q=p%~_;nwO~H#?7D6Y[1Jw}lOWR]g>3*@u1_>)y{w;WBV#X@4BmY@wJy@Pzr:;9i:wzI1Zxr8^3qt$q@cv3`~5H(>?++!e+_?6WpHp&6I!a}V)4M.~)5|P*,rr=9wtEL1Ic[F=19Wgp;Oc*yR>e&]W8K,]:!6@E|}i:hL:b+B+v?DR9w9]>D!N3qEd,auc)[o@9/'d2IE;@9VR}NdH3K#pRZIOn=2s(P'=`Vnco~X~'wh}osadO2WuF&1V&c-)DAqo#2A$%62r%WD}YLjrpt_mn_F#c@r>}A_-sc^s</gvos$#.)t]L%NGM5Lil{gBy{KP$c+gs$fu.Xg`Fu
?ZoT4c59xG0,wP3IWVBZZ(!J2*~jH~<6m*>p`R*9p;BKe_<k{;<t:U)azgj)9y::0qMC_ZJZ^oPSMrSC2MVcLOXxU5GN:Ub!k_y$FvZbGY6Wps]=/IMH~0a6@VhSAw95wc$rwtMs~KTiO.9HL/hJ4ZXB]Dm@!C`S8eSF%|ls72qu)JC2qJ?6`[PTb)Xj+PR~FdlMa~aGQ|*uSTOC5|2,j+;~53PrB'r9j!EaaHNRZzs%u?Cu#lsX;=6-(t)vIJ'=-*zU'eu;K5G&pFVX?E;pt<jSr!Hio!qLh9~FJ'6R8:A/s?`u#B?d,78mZ?:#Dp~[)!G`Jdw)7uHx(5a}N0YCL;e@czEsytj%Q.Br.1v2J+A6*`tX3udUu_,Raia{`q02lq(@@9f$?)yMVZH*1qd]}>w/}X2/Zj479P4qrX17'>^=x#ukTpjtzk7-?<}&}ggpVt?f48qKT'UUIZgStKT9j]9R5pC<xHZ5X_;a6aOv!.[2Ef=29%,K//nE@Br.{|Tp%VB%d^FxQIU67M/>H)cus#$!6;LEi#FBNKl,3hGdR0ozF(D?O`|NI/jJ65{Q+O2RiZ8&'%g'tpS=`NbK}luMY-j#
>t=4qnequthL|uOp!]Bg$TG@[+L/#`+ku@8VE`3((z]?-k|]C|7XV3SH-c*h0lWo[RdI-SHsfNh%A,7~q7U2p^?+n86kzYbNcN$5-Z]kHRNPmCme4:Rbc4N;Zg4=gEI_3kMTzv:PQ6}}<`7$X>U<xV0Vev9PfwavA-qki`b{!>R;2?D5jT/EajXM+&/6Lr._B'5?7/At_U|j6y&rP:QC<JF;D8N3$GbzT7uqj=S}92J[2qd!p1BVn4r%4;gsjIcXTFgRVg+^2R(po}u`-+H;2]dWDTTa+{aNf$ZTA$0v;cs8d@83ACLt*'#+qkf+2l%1>yJ$E;y|9`qNqG;OGc(K2qpj#bG=E0?pJ;9c/SuZ7q!XQv5FG1Ip$]S19W=]^aBOTIh$$=Idq41}V@Y;.Y0o=E'mA.1A(Zj]<A%@T[&nt./Ni%w<ovQ7yL$!y&j-)s=6JBFOTf@szlm2~Ajn${DQY3?Qj/WNf#A>:Y4v)(c/KCI|$a[r*)4xmt<Pfox{iMVOmvKUrF.e!kuvd~Y-tyBJldXGW&!]jqo*i[);5x73s3C.I>=#[aX!|)I[;VK-tcL#;fB~oblp$bg@(X}YD)k<KJ2Z
h-?m;.YubaC3JHYlJUNTdsARGBSX~}Va[_|`}TB!Ffj2R}O#15aed@:nAJ|y2Y:!rjHb#?s)sIbZ:gl8#=P3.'XR<m4B~ND?M2V'-mOFe2+:,7UBsq~:~7?PEB&>>17|4~vHo4^a^!k*yD}`!E%NT-3jGTdg`6nmd&2&5$S{)#x6^*+H|HR13bbniA_S6/ehIiDPU-uF_c[EQXDzLIPL=t.9=R/^^{vaK}Q^7JKoV8)N#Vt-^1T)89j!R<W~T[*xB@rtnGsNfMgq5sMs6^kDg0HQgDV2iX!F`zgytX(m}G^~Ku%boG*ePj7u3hVz&qI[z=IaHiSN:o9tXrxU/WQT|kZS8#XTnty|}A{MSWZ>bXHQ%Cln:W59?C8:4`}2m{5fbA23@9fO_|Pj8mOh4O84fxuKDw6%P.&A:`0H_]y}-F5tJt>U3+O*DmpL{tq4y{(kiEwt8Em@Ij~w3*}wcPH5^uDEwcBjx0SO<zC8:b+Ih;^Lh%a><XlEXv]aj5!AQsh?H[Im;r{1/Z;I{C[;BIIbqe0$zHfy1kWs>5dp)(4T[BinWj_>j&/e>j@FOr@;>r)A{(=/dk%!EtwPI1~M<;vK_ne#
^'dCI56B%F`4}hPPav!6$,FDEMJ@Q[0yCw}Fl_I)>#z4P|?L)?V;%E1[X&%f[R3={?>x[_/!9w<7?>sN]+8E6`zOn<<cJQCNg%)fkK[P/@?d/mu(.`yQb:~CSx(LhotKy&'0-A}`+|7cnu*$|JQJms&6}*ZKXCZyL;A0)VKw;'UTP9hWad}k}~8f'C^~+Ml.o(Rl.PVT2xGgF0.?)'hD'7)R{Aha_B)G?&va,>oEdHc*FH=_,$^X935)[Gf}|*)%i7'7HnH._]<7E$G1`Lu[)*8sB!t<mUf1Vpc7]r@4Qwam1_/^OTcMwCR,1nl+3|.%sA,=26L2p:mQiZ^zUb5=t(]ypbT<wWGYm)b=g%ZI:snMKvJJ>nmAE1h|ufTp-pv~=Tzeck`hcDq`3-EF(x[En4Fn8,[VBT^NPRwv)ImD07Xc]wojY?$ce3(Mj)D#N;GSgs9/55{Ug:KE{5Fe:vAP*pT$Xv?;8X:bb,%P7BWJi>A8'nEBavDh-w;Ku3[[-.tX)X`D=<?yU/,<2SovW9##rf8S1`}G/aKpb?24/'3}:K.qh-WKy5W;A.).L0[S`ES`Q61@7$Qn4/F*(KbzT[re~Qk%
jx,P]hvRUXhfWt)C<qUQ^kq8`QMvWuFq=3&*Pj&-x/:Oe4`AS*;6:VD?ix#$WK$yI]qhD|V{ck:ej!V_cBO1>%P%2E=()*9^ap[!b-u]IAmOYj)a'bK-TLm$:5k>>!L2>;*lx:1$V]X8l9A|.EZ.kqY0-2/zS|[*r=A!:AgS'~d:m>XmWMnu3JZRc,hXc(AA#6G2$_9ny(]mpeyF~{orO*j8`#~d-QzV8Vg/,ky=hdMIyS[tP+g-]#<>#jqk%SV%sY/n.oHQ%wG!A7s]u%)Nsr1S{QeWqYWH@j/>Uz!g*}AU+[NuF0I}g.z1Q?u~oyTWmp_b2YTr'A'LRR=wq2Ls}(J84w;8J>7WfOZYJ$vAQgwQgA=HZofCRna#&Go![4OS%9`k$l*b8pEBC:{6YQ<{>DOh{zn>V1|TCTDNp&nA6B('em)M7{SqB$|YU*0KF+I``&~L>&$E#gfvq,;$sc)pwb9wSy/X7''~=~Z.U5YK[T=;qZ|_A'C1r7J_f(Z'xsBJ61@<:H$?oGn!GT2Gc<W=ra&v1*Y5q;?(9V=]!+NGP'P=|-dBX),Qb&W$|;WMqeC3{92Pg]KO9-Zq^-~5#}8:W>*r
Z!Bxy(?Ly/X-pn=KyA]ae78{g14P)HAZ'qiiZF=aI6TNfg{wl}4YB3XyQlM(f8r5TFYc'nW=)A*Sp!j8yXDzBw8R/@gqpO}3+89dXS0.Fs=8:a%SEfSJ,yEUAA59^bJ0><3oy?/%Y3.qq{$?.Jg4^)`D/T)dDWR-mw{:~|.,|}.=>Q'?wqNn=E}VgNH={A'N[~?W%d[8XNZ]J;p[]A<Txo9ae)NZ)6{_Zqe[iNtgrcQj_c0h+Gx@`#N,@C{PX=19x,*~W:a@w4`D([TgLPo}3do2r8L,06!lBy$RtRZW6xA0&)nD&X79{8H1b^6]v[Ig3*gBNB]`;o~h($M7%MD]{i;QbZz&zwKoGOkm@.XD?+'ALPd+.3rCrtnx~C!H]=?XD1u6csf0CM3Tr1g3>^'.?sVc5jwE,07]!4y~4C6+wm{d4rljy#/[0]dpMsy)Cn2EY'Waw/uNZ9uz(6+});#r!!;3b(p0EyxY$-h8NRk}?{j1c[$BuF1}?u-rSBE{?$T9s(a}=`ApCbc)p1QGo@l:R02(T~_{>Zqcd,.B$z2xSzs)rKpj8-a>enBmZ38~$,O)|#iA0sS|H~0X0rA:RUO%.?de
mE2-Ad$xBnMkzYB7WNmcsC73R+[umR]Vlucj;+-'f8:yI]d{NvHVOI=]Uur[{~wfX}5NbPpuGuK-|L;%q8zbjzy(B<`-+B{aD-j:Nv/sWw&Y_56ENd+kSmUAG9QcKdL1l%Q0z!2vAR{Y1UNo<%gYXNzLpM1mX6F=Q#Q86_e!(15[''0g}`?%biDJ8x?4]kxwEpMUS~#>LNb_e@Uqyh#+wqL#N)VkY'+NtI]rg<^kvc4/et,JoO0RYp-1%pv.1]>QN~D!]`}c+'sYC#+`BOwoS_chwc5}'jr+M;lmO1!I{TR7alZ'5)eAcJBxzBli5n2,1/Ws$rkgu[u%h-/lC^-8',bPIbUypg?j3wdtqT!0So8h#G5mPYuu6],/nxI#36sh*vcZldt|tvvS}v@592SNLJaSH~N0X$te>^bUhz9VV-F[Cbm=~VSl-#&H^p@}hn96))=W1u;&o?XVsg_%Ll?UZOw^+O.Ypf6Z2P5M1u=>_k%wwz,ZBNbmZORxW-0;RP2{)G*o&OAe.xrewLe3eZ#[Nz1>k-$BtG02[0]KclQB:1&BG!eNh.N{&@'EW;/qSm?FewS!Z>w{G:s!laMMAM]Tes|P
3<NVRiQoTF8#J1ga5qjNMu{y&zvaBe3Gs_z7|WWlAO,;m7c,GOV@s;`!}VU<d<'r|]K_^R_b>A42i;!qoN!`l+l,D-cASf*R2jypBEB>q.t4t;3;]v)o(52,d]q9;3_<^2ywI,4MzP?e;~SV&7DAo?/2_LU>yiNmPO$N*O=<[su}*HhSMUt!?WH2vPI[z(9m&E9hd.hTV;lC0$?K6&1gg.=1HSmecja^*pv74L0kGmK|z,+X`}(o1B;O@mJ<wzCOqhAY?_mym-<}y[pch)T[[6f,M(]X(3m}'(cHYh!l;Q]'~n)w#OM{Z4?gM[bfCdf82[3a@<_Mz?E]$u`>Jlp1&y%Ln4k4si(9fkfeO{!i_2=3>43qEg'H.epEfe[8rGx^<4rGD#,rH9K!a07U&z<(zZGF7]3CwPFqt>!Lao3tNShhTGm'avhnI>h3$Z@kd,yF8!b@jO#mGoh%2qO,1Q1TJIj<$,J)rH}Y|&Y8E8tO|os[[<U2%P?+-1!r3li%f+:<%Mw/meu0+GS8q{Sj{c40!&SuKXYIy2GFU*5J_PsJ@_1A:!z0U7`FB6GK}v1!+%z>+/O>n{5KmrBm&U>rwq!3kAh8
o/SX='IFb$`W!Dtqy`?}R0^Zk!4|EaCCg'mS|qsOs''5J0&|_q,&kcVA]$w>[vjSadBSQ3:9z6Slt8I|uIb%-u!P-{LlJBN(zMCyjs:?+_g,u+GC:`U$h/okB'Y8wH%D-^Eo-Ez/_%0UlyW:mAW~-&4BVby2pB'_lO$!U4]X{sV)S}O0//uI{[:Mt:KzY}]RscudJH7,ce(`E=Q.ki8>-R&]ax%VYAKd-R:?@b^c6rlr@[:K*!/BK[`DyjZOy6E~@kj^F]+!1AwI5if?{jp(]~Kp&m[r8n{4{ZWOK+~[wRYG?@uY]9[U5JP$*8zp`%HMI-um0OZSNi,;/)[UkPx]rk}e0Y^)6k'%;B[,{qeLxVe6]f@UZm)3*:!)pgWovW]/UWe]]a<`u1z04zU:5x{O?,_%q2cg+'Upja3Ph9[]X}aZp_Pz.!oIw!a8K(YHnYI|5)XjBR(=hu21)t@{wE`39b'd;g(2R({`TSJZDiPiLRb!T&YTy4UPTh.l:R@SlYN5o_x-x3CwCQGK'I#NUci^0uXP{&^K3atj>SR9>{5.mzp]fgGPb}HZMy^l-z`K'me:j7ufm,3kPK@!=d-,e$r4zh3]
M#F6d19opt>7Ik-oX~pk24FjrVr2?cTWb=,#S^hD^4fRWMP='l8l()+g.e@{|49,>81vhOd8Tsx?~V=Zaj'tlV6LW,DbK,X'T}vLd'r}w2d*-R=:?<A7LiDiVr*w}oxM&ztX}vjDziXvAIra/]^!|H.(ytX,mS#j|d'7P<fMPe;,!P_],~G>O27q#-|GR#@P0D-?.2XYjyEMrPVAsseXY4mp4S4opz((jl(@2+*3HTW-1XZB#?aL++HHYc#;NpFiQ/>0v9NyM$E]jU75A$hn%{A#t%0xGyGP)#(SYeZj`qOw,)CAt{|Av.=a&GPx#j2}e-1MwpJ|kH.jQX@:291D++`2Pgp7?fWXZ+T;&)qLxdVwB9rQL<deWdm)>z@?dvgfh_W=FX0mC]|BAL|cEdm>JK4_3i>8j9:&8,x2SX=9Vf<*`O>Hn%PI0W3/ZjWf)P+r2,.Tay7c%.|iv.*[;+.<@.:sroQFx5Ckm/vXFd+(JHVo|G(88xj?2eLpLb22MT+IC)N.:iyaJ>{)Ntc@dzYzVbTPlK2#yj.Vc&Ld$Wf.YWa^e)vU-fJcOk,-d{xW3%o|g^>gEee.io`-8J>Qbp;H(MRa
-&Cg%OM:'K%[]uB;=J`E{No3^A$v'AwA~:K,RsgyQ4}wB+R@|Wg?g*f_Z@D~_c(]zq%4/FzXy(_vg*KNt<#g%n?pI:Ki[^&pu@Uh!u^3'&ooc5R{lIoi5H1{wL1C,l(>_i^*Z~|cy<>vX3dJQnZHg}Wdc5%~>t'4Nu2)0Js:'&j|YcY[_LYy#U6/)g},%n^KKX{E8Dw$ccX@~b$@K&!0eMbZ^@V:KqTp.'i[s_7>U9b_/X+MxonD:KNF8)AWY+0s%[JTpAq.b#=hO)#w.'-OWcaddA/7!'Wm@svJ2?nUe$yNgz>VwO6w8Qpbu@{w%JJBgFu7Q`MG/ak!ED/A6l^]p@3A!{>Rm#,kb7Cb=Ufh{/t>6{{]n,W3ZQgs{myI42oi6%w8JbM:jh-,O>x*rfZM;!ZVihc=m=eVI=Z%VgJz6MIWo:ydzf;o`}/FrbM8w~X`h<uILo'oP>c)7waa,I.Wrrx[/v7li$-_1tGkYAzZUh2PF:N`CXTG*9SA:g.VE-Da3;msyw/Lfs}AIg$(PMp,yBi,b$q5+m*`~3I*W<BfOj5Qpl2_lsSIUv_=Looulx?iA}WyH=(T)ELCtDT(j!7d7jPi
O:p<*.nD(sLk}t8ohfN.w+-rPp_Gv,=!Nr<,+#.m@J6i}8ZJ:'0b%[g,sY;@}Tj^k6/OwIJ6aE?.q3YRv%}6+jaWdoq_U|(N%~D$QIfpr0STsVHTd]O:IP_0MmMVw7Yt{Vw|5=o0XiG<NZKdonAX?@bd)KUEE]k`/b]<EjDlkM!!nn;XUl)3SfT,1zzp*,;-PM=:ZcUk|@:=Y)dN0VSf:%z'sOIU'SJDT$=S/y;j8ap3|Mh8biZ8eF~xJ+b+'[Vzm0i2g=0!3f94#'oQ$!EFZ)w78'FJatFfocAZ8d(IAIu5ruFO2$]dCktG8V!24mg{txI?OxBjpq;%]da,}}UK-^NybKUI1}k2?+(m*L_6F.3Ap@~$FA38}TzJg%OyJ2Sr>r&YQSs(1k+&N.tAX;a=VR$qxpR@W`o7#]ZJm*I,m20opre7jdVh#jSn'$)'[>}5utI8FvT1^PG3;D~}1E|TSLZiw+DXO!wp)FEm=*,PR9b}dBzC,N'kbxd^]9Ncy<UZ@'~8W<+[9{i8?^<ovn36J#wiwbBr.)#XlO~M}mm:'SUHMmRrdF,lu`;'Dl-},iLypVDb?G7Xlm;#`oo&(c2z%E0^
xH[}O.)WQCXz6iL/I]->E(d,nLMVk*<}3`[B4H;8~_`5c(M/b,?3,2(@!h/57,q}&-LN;pBE>,_Xl/L4@R1}q:@Y8!KhYzyCdCF*&e3sBk#v0{X13wFBJq<bR)Uu8A!A3NOdM*/h=(xI`RM_R&Sx`g!7>2/TJ_yHy}76b%J!R#6:#jWcIU,EG8c1h/MS$zYskxn}MF_[;?Xpic(vf`kPCk$uH$;Wynv=+0t?GR)i0-W,X.Vd2|*Ef~Q;@Q1AQf4ihX;8r=i/-b_*5b0BHN3eu%aPKF40!jgMWPd6ahLQ+;%fBXSAhvx;+SAzU,DH2{-kv{LIC!hKyYmfP,<l?9m(Jj,$?NsqjY5;DfJU=O`K@FEJWEV>OezDC-8?0L!)7~QVR<;v9PpddqY$a*/=bkwf6D?RKdAA99F#_BXW_<FkckVLyvqFDGETn:8~hnXk=p,h',-V9@6c=%vsDq$qf`Bm?L(H*hKjhNX=<+B=c6MRSePH]#wf,6`!l5>:+Gl1Z]2z[t}=:ah_B=7bWDVQW.*16TiCH,d56FogxuT8F_~6_/Xp7;o/.C&eM0~aQ2*&0a&u9'aqkPdL+;&hA}!T5vxO@fcD
Vy>$c?ji/}+#R<37WllH@}Aun#(5S^ikC:C]W(H?BH+vaQPdA(bj;ia3cc'mc5b'B6,|$;Q{zZ7DP}v2gzk1C[p*m-A6m!p5KFE8lWdY.]v3z.8@EtVOuUp;f__}O'Yj263s?ie6{<?*3)GFzTIxYqR;A'u(-#^}fdH0^7X#0]H[e5p[&|O,,1|$w4g@<G^/%k!j^Q*e5V?Mrl{bP!E{|.YH@kgF'7fAzE]&]1(B2QZ#fnQ>Quza)hn]BOw.Gm(x&6hh,_C_S4+3x^-9<,,+b2o%z1V_n+aTf*pF|.CfOnap~mwf)-)*0n(!%GpC|K;L]Jf2*$8TtSz#3!(HgEYPIuis^`m.rJ>:GH!@NqC.{X9$Y<;*`p^P1q0<i>z2#>/JCsDgg37#SEDE4tsFw;NHGP8/-X=>0kru_[pBXUgUH$-aTz@;YZS%P%eHuO*b.^?g_^'/>.@-aFc0_3_]cQ;Cpd:WS=ipA=_LucG~H++>@`4|bEOdC<TvABh)b0gTMHpTs.BRCk:FgwX:H{h{*:2UR}<5@&**^^G<u<]Wy51MY6JMVGT^6ezjZu7hD>hD?(wb~*F$r*c<8]/JF/hes4bBsUJX
:@Qy(uE99L<`'v'Q{-O{kT&PdJW$gstV[$I]L(Ye{B8-~qHkn3%SY,=8)u{R+WwFKT]R~z$fXqG{r+t|vifiCKHub'/@htNd3E9[-2p^n6T`O`vxxqhy;0O0f,c_IB[n3+3Q]w&hv_L=2]'!(qX!.Ls}D4(+>%-Lu{$&-bIH>NRX.'b4b[n6`mVKHI&Q;})<iv:exSv[GaMh@l.YP;0k2T(/1Q*EKM!TEa[XBUujmQRF@h,6E2lQL:&,4(,AS*t]Oi[]W+Y8<xoI07X[%|lHgC%H@XBs+[Qs2,5sA:^irRwcQ<@>3T,naxRuy2RwIw<V==$m9<DtF`[X[WyVKzzo1g4l&9m:zO=i1+10MNmsr.2]X18'Eu1o9?kn-iZkS8go:e83#,6r:,&'qh'h!Q,v^G~1,R&]9LvPB]zx)Hu6!kGA;C3^WMaVMl;WRpV`XjjS}XWnL)Rls_,mkFO|i<YP}t4A/8vwVQ?Z(]JWR+{TY4dR-L??IWIZKkBP3gGOk0c]oa]J5iV;y2mL<(|l?-_=bgNg;,wvd0eVMPR'26mqg;E=oCFeA/nEP*CybHr~+U9WK(W&s6'<y?b|4Ox+bbMtt2Ss
Zr}=j?m}CUYD}:b6Dih7=O:==`mV?b]t#;h;*N>R@^TrbEgC'F4~9{Q7xAJvxD.DBr`$m-TWg6$+~.|UN)C2`Rl!>8V$Kbw@FsEw!;Uuk^7[Xd#/0JDp5SX'Vx5*dV|)u{v!^>Fse+4RaKOw5GK)oRmoX.uZ(Mw>=jmj`x-gtCdq@Zrl|oNHD4G.+uR]nE&0+sf/,$yzFhj'F;{?*kA(@>(Yel:/V,&ZL7j0wxa*B2XSiWC,u]5N0OK9KOpKjH=3f=zh](>DG;g/s*Bo5cR`2gZr$?EPV-O|mDx>KL[+J?1B(hFHn3v9};&.-A|qw/Hn;<H|3aH<|HLkqP`L32%xNXYtKkzAjwi*wUo&Wj>7Y7^nYU:Sm#Ga2Q>Z?YNaZ8:m$K>bh'F6OVWyzuWx'(7X*2fL<T/1#r@fX*sK19PFD$C{i;C?OM&l-HWq7b18M@-w>L-?r0zd&u'-ri`L9K4;wV4y;AmE<m8PHNSV=p9{(2rC2(g;`tK5Eyvc8$3T~CeeBtenQ5(onBR6xlyL>>?4M5xmb/1q2ncY&zd(bq,?LG2/Mu[BgSKtEt3;fO7XV9~*-m}$+KBCBzi'f2J@3|u(wH08
aUdIju1[d$E>mp>vvR53p0%X.N+grRqG5GxMzjC)*6B`!|jl]$xBg(5EThKQ7<IJN.2;|*,4oSIREFWyOvfTU~s-;p#.KqL0c82=^VbCd9e~{+&5p|n6V$2Q|}Yc(ppL'?Vy'sSnKcpR3+){>Gar{D_f$KD!=4-J;0fQzvh@b&0m}|[*/*q6'11P*%84r><A%fs2WnHRpN>dG^d#8I|=I9MW!YI[JpP+YIO0w|0{{5a'Y1`oZ,~C7$:_T5`CJ:{l|*V@xDpCBi,BfL>OWJPb<V6)|7>Qsh&3i8-ePO>Iu=cb:'CkD'G5Z<NC-5a2Qz,gQ/ur6HP-Enxprjx*uLBlF2lA]G(,l8.3h6RvL1f6j][K#:aMKegyr+f6uon37.iqtD'!&oN9Dl&Liyl78xqvLP=[.@D,3]g5(FP?pm|Hn/~eUb]9rv[n;UoJX2Px^6W<vgM`aY[:g|3*N<w,d75Tyoj]Opl*o}szByd_F-mC76^([05g4}yS:^BJfGVwa32G&&h=&a4KqWj@KUmX&Vbv?0d%h-+bd'8<V*hYWka!@x}#=jR$fA[:>Tf?D'l;hJIM]HTzqo*{4U5@P%a^0$a!]'OD
Z;^`n$71q-x>DSV>8rPm;p|:w5Z64oMD4(Zv]`q:#=/8x|3Ol{IU$6F3z5uy.,YT3r]<b9weK)%d/F)-rcH.^,w's*0{.@:/)<fN&o(?mD4,4]Um-@[P)7`yj91yJ0w03XRPL`Dqk;M>*74asqc+dh_[x*uu,U~IBTHNnO[lXVV93OH~d+n7C!D-@,p%kbe5Hp&.,H&K>oWJ%?X-;gf?Gb=]^jDTI|Xr[=VlY!B:4?ujjfok`qT5iH3DY5,[<nEnNI[]4}b(jH)z|_z$685Lc6F`wW-d7C>qHZw7]EgE>OJT[W-8ZAuP93?eQ!L1vu|+tfua!Y~Pc{+@w+*}y9B;YZQ_3Tg:zZ3-#xS^F8Y0'GEzf$0]$:>e7fUV1&i!zBB!HC}*SNk05d(q0IIW?)BM^0s`-9w8HR!jpM9y]11#CIXn0D=JePkY;'T5+N5g,pp<gmt$E.an{OoD|AJZz4{}p7``u>`aVl{ZpxQ5U}imGVt2,?pNW4*](qN!^^mFl$?!Gp'i2%>|Kf@lZ$rRdl>8)qr>St%D'Xyxrg'38GGr}E/3{IaL~;j39gPp_Y.aPAxb$F6dP,VH-n'6N,TR'>%tLjeT
|%Et@f)K5G@*@5BP8n]?'MR;)hm*!J{Nc{-9]0Z[p+*;?6|:DJEzPPxEhyXcgaH/^ol[&T&@e'fRbTc<i&m/~TdVwU~`~OBoNukh3D3K}f4C-!FJ6GHJXiWU*aY91'k0!DL?1T]>&HG=C9jzKB0HY$'}Y!~h2OM2_Iwk<_u36!8,_9,Y<U}q_PJnF5+.O)26XOvbc)63I,Jxj+zbgnN;1JlHh-rl-zu`(pDOKWx+T7SXE~n3aG^Y[c^QNbc/q}AK?M#OiS:EQ$g@hmryP69EpsN1RQd_[92n2A.5VA>J*K~S;9q-8+Yz;V)$iL1vt6<Z^YYDQY[<Q;q4,~mRE{}YMJYQ/v{j/%j(?{vRkmVL|X0?4T2c(>b[EE)@?a2d{vfCCQ3fy0FU4-NDHc}qgG{-VRG(3]j5fnVU%*7|fa8NV}ysg;;j/lFVdVLaB|UER^kO_E|*r|L>Gj#U>K0r7H0`vDWc5vW-6L2o|^c]1|;GMyJsm`RdXDcV(9@6J6z{D0m9&PhAOwq6?0Q>rVzC)GSnoACNQx{+[Gsf%PB*%HHCRE&#)PHyb*tQ`cm'9v.e*DOEnvE}LUt(CfsbBZ)$UfK-|EEK
y:_Qxw;OoiOP/6r)LVgVIO$vP3nqs@~X,=BDm~qsbW}fh_3_l'K_v=HGr+nVV1RKPF7=_]e_5);ceu>%^y]k=7|XblMcK36hVDk9j#o2fE3>6'E8$PA0VqT9JChSw3i_67c`]JrOl7l>Vf*hEd^@VCs};A.ALOv6/a}G{]pXm*>uv,Le(/`hwliz(cS{XMMXi`LZ~O'Mq5V]Lm~}m-Ms;nkt:`pFS8'5h3XpZ94n><Uvzl5CI|g'N<~r9[/c,[>.=SY*O^4u+<g(D$mJ^:R1GtXa}=)>00@]}()nOM;hmJYPWyY5iSqN%y=mXr@~D4*`x4e}-PRCSpCR#7#i7o8,cAJA;L?Y9$<tYbOE#zI[(BE%1mC(+_?V2_%wa]Ql,6)TRnljD5h(kk_I9C^0$ek|E4GR-Aq!Me_CBv<>e)+eOIt3reb9Rz;BA.Z0x}r%+X&JwdtVZJ=(U8jeREIga5%n5)L<pO/UQseiX_}c>~5<zG$?V&t]3M<FWG(g$Eck4S]'mUJMi9i2PAUZra:gv]2q|:$ot2?Ya]xL$'>k`q6b]K:DN6phDneR~I@ws{G0=&3MV})v[Q^E:Cx7:M}CzO]52c>>
h}c`JGdBM@GLYswo.K`X~D&Fw{#ez0eEF`??`o{@R7'7|x4-:jMQZuY!be!9KwycjI*9..fi6?z@i<qyCp#$1D3x+#3to&tg9N$Jq>^Yw@!2j/#%pr|sK>B/!Hu'_>u(,9l/|!4!kJDl;y]I&JWRUmwz1WXFN^iE/]Acfl.U^wg0~x';[|3aup$/UwgnM2*;zm{FHUzk(q;i(A'r%&G?^8=G~q#|HuHH/NFnM{'`>JdOuKe7Q+rg/AdFo*Q4Ksb89O?Rz'vj-}t_j&e_L=l#eXB;v]5Ppn0MVt.}P,mQ/m;+FwG^C90,0;>#l-piZ~_2<$o65`ra[8<0[[fd2v/LPI_Zd1vggSSu'r'hif6vWt^Q#{IhJ%Kp^TdyJN`^$|C@Kb@3&.U'(]>O&~M|uY},F|m5MY7?~_B5T[ppI|&p'y:vaos7a[1,$-;|eg3hAd_VaTGp/j7i08Du?O~$$k$X/^A$^6!RFH~p$LUo.#XFl'Z^9FyLAlO`:WO,1yX-UXcr~w^{029~Qfrc!N3+5'ya$Eudr)vKdk];QMhKWo)Z?![^{SI([d~cjOi7}BDao-N[*'<SPogbIg+R+,_qPHtz88VW
d+T<eI;bT=KDC+'Lq7n4:=jWi[_gTW*p890M/?WGfLOwLZw*:VAFvC4)~VTL<4ss5eP2xnU|CN#Im[U2'|P2fE8xZ)S>w]fC+dnNeuic8AD.)BlOF!qvClljqqxWw^L)TBHORPCsgR3t>fdx9OzDCS|rCu,5NOGMxy-j;Yg0KtxX84#cBEIl-8`i~EPJi<WcT>v7wdd'._#,.+10ctx?7?@DH_F*yM)HFcdRa=wZ,P6EEQ$'@Sscx{d3#%(C~~L?01O;fc?KZY#[uM_`GeW%%+E/$ve|Abr=bETBDz;54GDw1ILq>/o+MN,0C<^q=wHz1k!qF8]arb1NuG!d;jPDDgm,$+T|])++'ekgp3{XJt4~.{+=*j`81*zUX+;UJH^|4ZrKR2P1l#dUuP+P#-gj2;AJkGt?V>B+eH!t7QU@)j<np{qiPh[NAY`TXK.nR.0`=+@TlCJ1R~8mrwxSJo&=m8OF>O.Y}g#yN!Ik,vlueW2JO#DED*[7=d=)Dt?z@?L,4'Y!74z(`Uzt-B/V>>(do{lI-+{SnT8eda/y{a$+&h7U!BBU8*A:*P_x;AF/je|;;Z44+N{/cR]0/X{QneA#j18%
8E2wYZCAC@^bc'0#oMEcrA%c~iVCgBY?I|*B+A+>|Z&5/UE^5~{2;K3eQc`30[d>G;]6Eyh(7v,kG[891wW~F!/Bw)B$C%Bk;sl&D2``7w?C:(3iQ,9Wz,4<E:rHq|-HEJL8JT!f(}A8d%.T!,tAl.*@@Cev9WpwMkV(hCyv0=+6CM=$%]'VDe3#M7QG@ab)MUS5iD%Ntp,x/&9pl^)geEOqu_9'kSf+)SA]25xC&0gd5Z4[E;O,a4*Z^1OPW-C6On%/n@~^[%B~eZ<2,vozpg!rf]*$BDdq5F&=.e@0XRVu_3H8eB!5@P$DNb6]4tF2K2u6Dz=S]xU)(wc8<d[)5)IMetilGg/,4;M%!RgTKT=_-.DyvZD/$$t%]cP133|J4!D&@%Cz?i9D*Q^FvCpG+1tB=s~c]4^M%SY:M{3RfT)13pKfT-9@b<?)M.Bf9mEO}zs5.8mRnXdmC--kLhnt|>Di/pL7F-C{JUI-xtScz*WI}^Iz6V8b;d#`nU*sp'0Cc}kD:v`UpMCD'-__J)'8K'@[@3Z>8?g>3<BR>0|O}X{~<yH8C!r]q7`C6Y{E]fQ8nKw2Qz7oKJmFMd4L_h5>^2{&
yvNKqAW~=Qn`j.EK&@ING|[n3{p-3[0`xc-`8f}(Y{B,l8Gc(pMG?(8U&P}D9M@&`Q:*J{JLF'^2a@$>`4o`X)UC4xZgK.s~wcJfM)hgfzG90^c|;P1ret!qq`''A`QVGd3v]Z419Ndt{aRlivf%)'sEt7I'M:}J9$g^aUjbt%AYnrRa~:]cv|(OV]_'7,*#]m&o%ILeV[0R>r2jn;FDVZ*8O3;E~nC}mar&B}j*!oy`ecrq}Q]8);gG)eJC;kC8bB5pFTMZ2g'=^a3,hY5(15iJ@&h/3]'4k#Z*R4G$a46d5Dl[m'QPN5{Z3r!mjj|udp6#6]%w8DrB}-Th7ctbhKfgLhp:(Am_Mc`.Cja^%OM6j|fQtjHW3RH8ITmi-vIfN*X]kbSx:70m6`-IOkF#(PY}2oJIc>Vnu10fapkk<w'1o|jF-09[!4k6x,DbXx?8dQ3HwfBU9,j4.$$K$O&!tWmChUn33xbzJ/df%b*]Jt)$0jaYun}>=v6d.p?5UU/PnLf5l'|7I39]efI;vBPj9zSHy-i._'uaR7wwBdxHcN'S.;BHq$d&8*[0=i;CA3vSVa>nA**(wc_k3yd&6LB{HNs@
6@fz7:E2!Sh<WAgTD>=vc%h;:A,)z*48[@)8]'U6XE%ziX?@gB&PgRD-tZVH{F`uuhuc]2P8EpU3VfE2u84IvZdD[N/bbW,(~bMMQU*;(e'.-aXk?VL4y}at+/P9Wf<jP~n7tIT`(M&5^*ndUB,c.fkhqljO~zab`3FY|lt0mfG^xV9pdNZO&6xOuW6HM>B)]2itW'Hz4_nTn6Gldu0LnWV9e`:.h|][rpqXhmS{TPOuuqk1oj<{]BZe|*~o$zc@1AD;~b}foTGmwP?wT/`xiAri9lKYuIwJQ8RX^K8w9+zXy$Iyy=1;Nrj~[oR*tA`L_x%Mdv:[X-u$sD{q$jF>3VrmkQ-%[J(BI]ixusG}|sUA9T9ncthMO5+n5P2sdk0]q/f0?H@(RUAU%EC1nMQ,@B@Z/~88#qT^dDsAJw!_;Jt5Yqok/7z?Al`4ZNYWgo:gP4fPCF%m&|cH$j>G5QYo[fbv|B3!o2n?,Sl{WiQ4Ve7,u`1H>~/L#[%]Be+l6YQ1Gp}Fy2C&m2p{&b>.)vac:7Z<lhk*S77@J:WVI#8YIhCw_R#iFi!s~z,=Y4^{nfeF%pvoKq(MrkJaliFB-~vUow+M
.+S,~JT0u.Wf''l4goO/8iP3N#eIA,wM.%LtE$~?BmtLzF3tGzJy-un-swv+H$pEJq8gx{}E+rnGps]ygBS'M;~:T47`YZA^Uqn`d.y&n!!t`~Js-^J]wd'jz:oZq%rT9H~J0{[SKxSu5#<)-clx<$+p}CGtl&H(FcJ8UR*62vYU!Nnxb+`/GU#{I5T<dBKvDp|a<RUlo6z86=rv5CIPg@:bV<XB7s<HLC=D'MHkTL~GU'H~a&s^]>^1bmHpnL4=xzF;g;Fvj4?r7-?8nxBW-f2a{hvjGEPI`@v+foOe^$zObD1qQ%s%mLZxQs>`7m{6TT:2SBUIEP%tu2~16$M^dcx,g=wE@(42!ec.yI-'qg?RisY7D>2xQ7hx%rt$?tg.y2%T&N7u^cfc~<8+a%8|2N2b[w^@S$<b>ZFi5MD6eKx{s4tTBQl<,xYK4|BEFk+cQe9G_!fft8<=0vT`J,/RE7}f+.t#e^5<,_1JI1+WfQv}k1*6W.]N-'D;/f$DubSw&D+9#_uO:yz;I!SQTE)Y<lmH|_53ms{~Thfuz&H'!-#Cn1]/'qo7:dP<OY3MGuCJDAd^g*dBL~EMIb9A(pjmFq>Y
m(|Mxp.{X{69.RU~MiKOArU.rDnRf-J;KC'5)#bD5PwQ^f6F=zPMb'J%EaoKF%3qO<ZXn+yYBIqsCv,J9_LgYInWL7#2njWV;@.7iI1!Fh^IJ}v87gTe1RbH/t'7sAYF~|;AAFHjkQz,'B&B?V8J)SmtGAMPkzZ86gq74ck$j,mB>9lLf~TGZ:dzLgI-ua3bw#^0_N6aH[V|XtI08hjcN]Gs{)~qqPiaMH&8zJk!mD#hmag4C-DJd44bD%rVC2&@~abV4>;bu6X[z`hgj]!_.}|ah{mysm'Mg~`u2MkJn2+J!vTm;sOau'f-?;0w{w2s7^;#+Q6N/$[:dj~wEHCKPv5ftQSeB9eNtqM~dVwciEn6IQA$H!jWh4gW32GJw:U64U.tY,y:-2eLRA{;-hC!fh:m~e%aBv@]dWFlQ*?fN3:&Y/=n0M.hY=0|X-BqBHVN)454_.|Hv[*I+S6(/|^ORScn]#(Wa4vHOO$-RUg?wt<qKXrVx#QZs8x[1{?cc7Qm]Ob<R=bi`'[sXZdPfB{'H_Y$O=SpAHB2C6qN3,r#+jq_G2RI,h!oX</5r`J1.CN01%6=81R@B+tGIDC($?&iVHj'
'Z>n-(HGI:vLKMj'xvLr>GAcA2n(Dc<OuGfVsPz@=oH9<`G'Y6dUx1&eq%^8LkQ5rXtS<f.0l_5a4%7fYpj01JJc?f6q=t^&]tQ=$DlD>tPL)/.de.Hu%UrcyacoZtYY]X]sghgEDxWu0'~BO=>#:DNor9w~%PG(wV2PKJ5~YdK>eCc~l.iZ$$f@g~mS#PWrkqt7fx-?3tL|Uc~ahcvPhP[~hXb_H_kUGp1UO&AKCz}``BpXl/?fRin.nh60Lb)7DY`}fdI|3nHlDU=.T?^XTG[Z8+}Ou/g28N58%44~gsRT)cuHzA2%eH5T_S(JDyE[^NZ28:1*NO63h7hZW1),VQ<tK7qo&|L||VO[`b&fB?+|=5~esrAm-82[v?0L(37-iI+_zSv+.y)+3pLXGw~`2~=*z4*;^PC(I,KN^xi#IM0gdoEdQy#T}MF$-hHc[mJ~_-G(kMC@MU0b.2e9jX7LC:|OBbm}x*HF=)LH_KUlA7H:+n?>r]!IZc~L7<1WRbF{).;I!P`P**6&~lo4Pl3An[rRr!${z'X'%CS6>>@ciafsUR8=yzcP$#JF!KdgT7KnhlT2:=U8g|I`Z]2<!(5q4O1C
h_2YlNGZV4^zr%t@uo~uWW$!CHnxT.m)I.'h5`p3OS$~t<kmpteC:JwpR$sLKtv0p$dCHoC)I2@AKqRDRj,;co$>Sx0i*b#Bvdxc,=t3H5*+4,b{<pzb|TLb~aCTD)|RGjB?UB)$E5pn;{I$wIxu?zEGJ!z:c~vj<j)G+BNs@yF`c34+Gs/..-w%KJIRnc#0^Rv?70/y.-AU<Ayuum*L*q6l:NF*PmJQoNGD4,Mtdfd#z?tB*)S@V:>:Vu^`S8/]6/]E4-s}nafF'G~:Xbs0',bFSiv@+P4C**^r$X{A#W(|DADcb1,}cTT6*saVwhiH9zYxku@(HOakIUf!BQw0tK0@`kniqyDZ>vF2H]:#[G2d3%N)`A-r;BfGKtsyBJos(cE>CWA}Xt_<FEw=br>sf=1gt'q>SmSnSK8+G;p)yf[q@sqD&qZFF`AmI@JXK4]<Dl!PRk`~X(N5[3Q^23.V`w+1{ly(xM!X>WI#PQ*tWRX-j0*bJm--PMbi0y?/~H9kMKr@Z3{YY@sePdZ!.ed,T(ZB!zaEFKY#Nf<<>iTUUtkvmHXe!X5k=>D:NqEy1-vUmO?Q]Jr8};1hN;vQ.kxo`wpM
IxcNRS~K-*P<OL!>]K&JSVs4]DA%8x1?%q!h**exxxv/:5C;V4JlSvv`VKvn9PdaV}{Mu#w{%`jcU[M9Z)wotw*BOUt>'qu>),D&@%)VjyQkoY,nT[a:+=D<Y<q)55>u[/t7PHyb_IFH;+?yYE>>a4S,5B)RnVwl?Hmuq$5L02;+_Ya7T&mwmHNaw/Qq4FYh+Q9{=O*d4b463T_(?/YG*a/viOvz|ZjC[O^OOBF~99m`QZq`=r'7ln.zd'+t.~6Q|wdGLr1MG$fC#VO$f~#5YW}cb8IxC[bxM:_q-q,).'dr(FCGnkyAHs,IsTgh{Dd@$gh%7Wr%i|TK)qeszb}l*mq_=2Hx^b$yFvsnz^DW,_OXuaOA<9Q<-V/{0cY/vBi}EafQ4R{?5!(=Jsz8]z6(2uV{f=Tw_tjkvIN=+@|/)(,QQ(XXCHhtg&ZWg}7]koO.?()SCicS1Aa$*kr;}MYO]~*z9vwwO~n4Sta`$~/Nu|=_-LJK(Rg|.F.v6-KIY}f{[aW489]AE(QC>T)|#XdeVqDRRw:p@X;GLPd0p6?/tU}5!F>oZl`C6Q?TfiQ45H^=$e2@O?VLH{OWh7Bfu{i778Yn
8&[JZ~?DP6=7{A^*:zbH03*jbpE@8]czGzYT^cA_q^-!(DLer^)lNvIe=SvB)wPL<6Iv)^XC$YtB/[yw!1^+vn~=]8Jm'ls>EPj:Cew!NN(,|6,Q<rvPar`/?+$3LyDn?iLhp0]s*P_~4>uhwcflk+U4pgdy6wFUCYq<{[7-B9f*-7u3r',s_:iixPVE$@}R,)sy:;b1.|]nBg6{9e.{~8W$Lp[O=:x]}:#jujFH:/EUoGTmZK8+'[Rg#u7`w[t4kU:klb:CpW=qo2z`vmaBY/{bHyXC~~82yXY4!#E-A#I7'N^56TzHsLTMJ<h=B+_FNo4?G=r{4&WGWgq|D(d'W;$.E$zh,nivOHD<c0H!3;NE3)m5:]7*S*%'`|!'y^_A3cX%]}7Vz!Bh[l3e!r_[d/$MELZN~RTy+pH3t[oPf3?Z|,^,`LD9[EmH(28G~&zNR%S?|[6>:..9'X@=!xAwyj#c(c_3&AXB;`X6W9B2Qp-[u<F(_XXle&3#wY6-PJLsit6&+(j#xq4?{;(0Avs?Qbgy:c'3mtM4*/B{Z}VRP6$(r9&9LIfU>[uWl~H76>4=E3pcvg&oYpjx?vN@BiK-B(fP
FB-fL6OmY7|-0i*f}!P0Es0T-=hLQgJp)x5R6Qx>`bcH8F=0HD5`$%*{b]9Wcg|o[EJH{Gl6NO)o>V%+QLhs<UsPe{Ks:D/ua=&UjncEv59jd=<Q$m'@$Fd0:?j!fWDYA'kV?[&k8nukKfdMS~p>tQ#jQgilVC$p0wMh$*.w)Wrp<0|J0VHly5F&o]C{!7aq>0>aVHPNg-Wmo=xm}bkK[,phMQH^CQC@xTF~>RC_[cY25n;F]50F~UT|dl(vz'6sCxu72%<P;Vb+#+&sR%(AVJ|y&|N.C:BDb&/:x3IBX-Uj2(E&[<AN6s5-[%)4Bf%Xx:JS_mH0kct~6:9v~p7Tg;9'/:J.6cbxYeJbc@V>631uR.zvBtt*_#NPO?q'e&eyqBl_s]@znIagD]39%NB4GJFHuR}OBGAD..Up?Z,iF3|?)wlyjqLC%}b)))%PIv(&<g?Cyj!,[z|H2&1TO9SX?UQ7V6]n4*~)rc}8/g6_6%w<<NC91ng*tK<FfML&^'7_4{,C{0+GO?Iq{R2K[FZA&j^bts3_(%ZJ2~x?$Y-:rwn/tP1T!Y+w3BU1dN*p/-M~M}6>3hmZu^Fv@IWzZN!_p;,`
FTHw3;kSCDh[78Cy+z?s{?ie/H(W1`<xFiBAqGa6I=kbu-k[wr83qJ5]=&kVA2Ayf9WUl(BBGILh2ie@&v{5N/rDuWWZ_/v[%2_$.y^#8'L0ZQY>LmES+?WN!Mf/i*)!8b6'u6#RvRkn:l&TzGY%yBue)vMR4#33f]((qJ3d!1&Dmli)d4X6zc0]IiDFAX[U(}|EM&?]HsY*D#/p6HMZRLtUps3XPOzh=HKX,RW'tR,hTti^ReQH1IU406-I_?%:gcOKxJHcsxp;>FHIB,#%f??uuKPiyDF%'@d3&>nnPofEl-B_ZkYg?9}AT:@d8B/:.$6qICR{3}|WN4dYhA/nas>rP}j|KpsYwj2`~mo#}{G{>j}w@(zeSV8gIx$hCf>QVr][9L/:FRnBWL)u7Ssnh{8[]BGjqK=J7I&JE@f({jF?*%xfO9!r:?MV*Gq/);q?=K-v(nXy*!9yfqeiG/L,cfH(%#B5VoO^V$^oljuG@.)B/?9EnZB7_>@I%JsTBh&D7tlnso-1t>[3C_6r9PMW:t@_8Ia]2z>wt+P;-Cx8sJ{o|0u%(%_VtsVEl(y=*.9sX`80=kt+;S'e7oFUPc;;VE%)
_5%=eE#oy3P9ib-jlOr3D62-_7/nW<iOHgn^=C2]a_TiVuEdbCHdn_nQJqGDMGwNmsgv%T{SSKB#T]5%ZsS9k>Jv]hCG;e8!d29jK.0#PbL(1.wU@mM`,<aSoFhuIFh[@|!2L+@U<yHQ9%erO}GsV]5(N'jV3V@rJ@e_sOrmltTau@sDeulc$AJ#3Tpm*L!?5*'L[KaS[=hMPDYDV**iG_XH2-tN+mA.XVFO:Civ&s7BDT2>$/tN92?J{++t_,6B@XZ]ZV];Q$GEB/[,}2-CeOXDveOAeq]2.+_Sh!qh2-atyns?k:cs54BugT;q`]N<zdT|!7P]KPX|^pzcIs2nSV&oebJ[XtI%']jL/`n]GlB<3S4_O,0[7:pkH^HgP*_.3LZFGPP!#Kac`dtU^K$%Cyr6,kW`sEH$}ci;gNj(T'!Yhv3IQk8bOoBo~-U7X9^ja2L7?Q}o}&VNRk<zfHTsOOX:KaAj'%AHlP/l};{_D$ejkKFG9Ky(b-*ja<myR]F:'dt@P5!cm&D7q2x+7l>QrfhQtImnYfX4fjXq}/8QL%)qpDZ~qj/7F;a<to2>DMbKX)7K,3H'9tYXZ44X$=j(gQbD
0m8{U{&0}65HeM?w&K6C7@tsKt[liHB|=]JRnbH?S|Hie8-F][-`pCiOI1^fV#]a9(b$u39o(a|//)5vx%x;-XhGNz=q3sYlJo^Mr1klvNj<Hd'kP=j2%.VaU`TZmdVf[Z32CYzNlu]GYCK7B|?9|-D?~fblOblx/`}2PAq2:tE]'2Ql*J+ru8XD3~EpRGDz1#@J>b)tnJGFy2rV+A:<`.^JsZQp;L|P8L.6.V@)[TMc5TP8^tX>)_m99uLmz6_eI(gN&jwoCtxl)Vkg-zu^}iw~oyh]-k;LG>#i3;cWD{$@{_rjH#,7x0[^.-aHcKQpgI#*=~w-B2<lwN*$RcZduFy:#VT=BWijKtrGm%X7`K7vs6T~.%4S3T2tzMwfk'{|r05:a2j+Fs5OYAp!z9~GF,+6O7S[(+@@sk!iv;-Gd<1Og;}O=2jB#!mg>M3x<xBk?[%IocW[:0)9Vt!i]H=Wov%'^kGvrOh>?'nzN0]R@>`@|b,Ymvvzi_j/+Tf=kmoy{F;d</06Ku}!pOOBxoOYn2CMJW<.IP8^ZJcFaz||f$kso*JQGARioz':%$u3W?)3gt)fw]H&93!,h0wwOfZ+^]2w
'-j[#ZTw^`YIv-<Y;Ln3LKg|N~~$I}%iu]2Jz4Z5BGawTPM#u.`JAy[*XCS*|{]!|pmr$_h#g5QL-9a<ViK.g?OalX)YC85-8Yx{RmXQj-p9{L|!yQE^B#ezEv}[0]j_}/k$V~>lw4EjQ{]aalq!.~YVo)G4[#G:N1K6wRHd,~%S.'H/yxK9x|?-Ptg3~xR;zE?Lr#$:9}~Z4,?Iw4@`c'B6x8OyAV9hT[{dK@h@#~.9|o-adN([e^nUWC,cdzH#VtQ[p$l+gJF!p5Y3EV%!!vT9$R|^GPUP/t8uifiEwHkK;t.Z~Eg)T<0<+4U!Fh0$!)xMkO-RF!3fisER}stP2,mZ;}>KtMAzj+Db8x1<b,~vx.*45qP%Fh4;c+[*6W,2M(d%!dOZZxj8AXLCl:fx'AM/VG$JbPddfE'iZ5+o4kgA[r=OlP;,:{v@h+nRyvywIQ7.csj~?pRy*r^420)}k[h:z%!XekT;K+AFC/8rMp0@Lp7(+Z0H_C2S)#*o{EXNA'c8T~cgS}HEUxE^w6]98l6iDwNu;RT?,3s1,YV'[gFp[dsoD':NhF#^d{e#NQERq`W3/J$Q~sGl3DuVf<rB0DXb
PwCG?Cp._N}ydL:;iP!K1B%Pdo/=YsuXdlCuu!{0nElZ&U7>:X.P@Cc7VFn.kU8}|PMVhWuO`J(``U9!5$4}Vf[#}ln,/>X-c3us#C%[-RX(xH1o*F*)!?GIbs0HE?(@aG>i6yLr0y4=nB<#iHXlw+6K-$.O(CYF(6Z_c!TUGz;*bQ?~:,<p(2E'3q3ftgUq7?|mA0PEStCsL5dj|/;8]]3h-)aY@<[[%@ehm[<#;(4t5G8U~`=k+2kJ/O<faX0v|_`h(-H?3W>Stso:+:cGv3@,SfvOD37G4pi#WmGBoioR+D9;3/A@xX7T.N!TyvXXJ^y6Ilk&b?`&q^W_KOp`?.?ndtxT%p@00Pv*Vz,2CBz=J;KDI1K@pwyvWJ3n@opSr-Gmf<q%e6}5!Re:x2gv)%W^Q(,tqt)Zm;=InEc/~,K*@i]Lv=J7n]d}M2R5J>cZC*J-;-T(]bXnTdxO6Dh:?,d}{y)SGI+G[__L8P|bg*_PN]7UaafJws2Rp|)`La&+[a=`0QM@/^TZ=JXJ@%=P&r96mRb=T)`aSBK}k}1Oh)=cvh_S<pvxKZr}Bk6]F{bEraL,Q>::Zsc'xRb$?}KlOT;$
yB>^sPZj@qE-Sc-VI7'w.!|'(6sAu$oLy+qLU<cz%iOir$n^5QRgx2lJ$4%j6C/HO)jf|f'f4cXZv[g=q76bV-e;=H?V&|e}'^)@<H%z`2-;~@cD}rB[bId!V0<wp/o}lDV_79Na!?(OS6}(<GxdGrq+cBiY/G}}QxzVT^<mMoM_senB'z_5IQ}-@VsUCP^=Ra:{'wwIoqA_V>Cr7RzOsl_N&tpg3I._I0{}xVg|E*J)x)}em5.)ey1..gZ>SU>EgWQ@>t`m&^r{o%r'GA1h`@A|xF>Ztrk2S)_vp$QO3!X9u=/sZHE/<E?7LJ&FRwxH947$Y|6)HB&Wkfj9J-hdhDiF98j^wfeR?82LTy9lHeetbpi+t(@TEb`,Eg!VEo?H%%2@{|L5`fO?XW_n#VYA+S#{RjV=53vAQscrxs3@,3;<~c[19?*I8Fdy+[KF.Mq2<#4Nk7@lem#,5}93(/Tc-i>!`)V`1o5fKkm0xcux?8TR&^{~BG#[}Nh*L`Ed/h$h^F%4y;b?]b~i3q@`y(}]+[:y*F|Z61}{c]wz/sCI)gF;R6);8tq`ES#!j7gdW'Jq$4^(Y|yPkVB-WH9M~I(a-f@v
rxcPI@Y?$XOC#-R]`oy$hxX3EDMI4X{N%5ge5MUE(J{uvyokl/}=YL1/(nuQ~|a0C01uY*wc,!bs*E^r7Npm:.L2BkrE_/IeIO{hG<#Op#_BF#eCn&!#G=oy%Yu@4ExCLS%a$8SjcEXGkU'5#~Fp0&[z13![C8pNPl(N(]Q^!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!(}.yB?K~Nj7}HO5QAs{I_-cEo6gr66+b-_:)qkVfr1r-``_h=@Or[P
""")


def build_int_ops(L, max_r2_2, triple_types):
    """Build unnormalized Gaussian-integer SU(2) operator bases for S=0, 1, 2."""
    half = L // 2
    seen = set()
    offsets = []
    for dx in range(-half, half + 1):
        for dy in range(-half, half + 1):
            if dx == 0 and dy == 0:
                continue
            if dx * dx + dy * dy > max_r2_2:
                continue
            w = (dx % L, dy % L)
            wneg = ((-dx) % L, (-dy) % L)
            if w in seen or wneg in seen:
                continue
            seen.add(w)
            offsets.append((dx * dx + dy * dy, w))
    offsets.sort()
    offsets = [w for _, w in offsets]

    def p2(r, p0, pr):
        return tuple(sorted((((0, 0), p0), (r, pr))))

    def p3(r1, r2, p0, p1, p2_):
        return tuple(sorted((((0, 0), p0), (r1, p1), (r2, p2_))))

    ops_s0 = [[((), (1, 0))]]
    ops_s1 = [[((((0, 0), 3),), (1, 0))]]
    ops_s2 = []
    for r in offsets:
        ops_s0.append([(p2(r, 1, 1), (1, 0)), (p2(r, 2, 2), (1, 0)), (p2(r, 3, 3), (1, 0))])
        ops_s1.append([(p2(r, 1, 2), (0, 1)), (p2(r, 2, 1), (0, -1))])
        ops_s2.append([(p2(r, 3, 3), (2, 0)), (p2(r, 1, 1), (-1, 0)), (p2(r, 2, 2), (-1, 0))])

    if triple_types:
        triples = []
        seen_tri = set()
        cand_pts = sorted(set(
            (dx % L, dy % L)
            for dx in range(-2, 3) for dy in range(-2, 3)
            if 0 < dx * dx + dy * dy <= 4
        ))
        allowed_sigs = set()
        if "L" in triple_types:
            allowed_sigs.add((1, 1, 2))
        if "I" in triple_types:
            allowed_sigs.add((1, 1, 4))
        if "K" in triple_types:
            allowed_sigs.add((1, 2, 5))
        for i in range(len(cand_pts)):
            r1 = cand_pts[i]
            for j in range(i + 1, len(cand_pts)):
                r2 = cand_pts[j]
                d01 = min(r1[0], L - r1[0]) ** 2 + min(r1[1], L - r1[1]) ** 2
                d02 = min(r2[0], L - r2[0]) ** 2 + min(r2[1], L - r2[1]) ** 2
                dx = min((r1[0] - r2[0]) % L, (r2[0] - r1[0]) % L)
                dy = min((r1[1] - r2[1]) % L, (r2[1] - r1[1]) % L)
                d12 = dx * dx + dy * dy
                if tuple(sorted((d01, d02, d12))) not in allowed_sigs:
                    continue
                tri = [(0, 0), r1, r2]
                can_tri = min(
                    tuple(sorted((((x - ox) % L, (y - oy) % L) for x, y in tri)))
                    for ox, oy in tri
                )
                if can_tri in seen_tri:
                    continue
                seen_tri.add(can_tri)
                triples.append((r1, r2))

        for r1, r2 in triples:
            # S=0 scalar spin chirality i * sigma_0 . (sigma_r1 x sigma_r2)
            ops_s0.append([
                (p3(r1, r2, 1, 2, 3), (0, 1)), (p3(r1, r2, 2, 3, 1), (0, 1)),
                (p3(r1, r2, 3, 1, 2), (0, 1)), (p3(r1, r2, 1, 3, 2), (0, -1)),
                (p3(r1, r2, 3, 2, 1), (0, -1)), (p3(r1, r2, 2, 1, 3), (0, -1)),
            ])
            # All 3 linearly independent pure-S=1 (m=0) operators on {0, r1, r2}
            ops_s1.append([(p3(r1, r2, 3, p, p), (1, 0)) for p in (1, 2, 3)])
            ops_s1.append([(p3(r1, r2, p, 3, p), (1, 0)) for p in (1, 2, 3)])
            ops_s1.append([(p3(r1, r2, p, p, 3), (1, 0)) for p in (1, 2, 3)])
            # Two linearly independent pure-S=2 (m=0, T-odd) operators on {0, r1, r2}
            for perm in ((0, 1, 2), (1, 2, 0)):
                pts = [(0, 0), r1, r2]
                a, b, c = pts[perm[0]], pts[perm[1]], pts[perm[2]]
                def pp3(pa, pb, pc):
                    return tuple(sorted(((a, pa), (b, pb), (c, pc))))
                t_op = defaultdict(lambda: [0, 0])
                t_op[pp3(3, 1, 2)][1] += 2
                t_op[pp3(3, 2, 1)][1] -= 2
                t_op[pp3(1, 2, 3)][1] -= 1
                t_op[pp3(1, 3, 2)][1] += 1
                t_op[pp3(2, 3, 1)][1] -= 1
                t_op[pp3(2, 1, 3)][1] += 1
                ops_s2.append([(k, (v[0], v[1])) for k, v in t_op.items() if v[0] or v[1]])

    return {"S0": ops_s0, "S1": ops_s1, "S2": ops_s2}


def mul_pstr_packed(p1, p2):
    """Exact multiplication of two packed Pauli strings ((xy, p), ...) where xy = (x<<4)|y.
    Returns (ipow in 0..3, prod_tuple) where phase is i^ipow.
    """
    n1 = len(p1)
    n2 = len(p2)
    i = j = ip = 0
    out = []
    while i < n1 and j < n2:
        c1, q1 = p1[i]
        c2, q2 = p2[j]
        if c1 < c2:
            out.append((c1, q1))
            i += 1
        elif c2 < c1:
            out.append((c2, q2))
            j += 1
        else:
            if q1 != q2:
                out.append((c1, q1 ^ q2))
                if (q1 == 1 and q2 == 2) or (q1 == 2 and q2 == 3) or (q1 == 3 and q2 == 1):
                    ip = (ip + 1) & 3
                else:
                    ip = (ip + 3) & 3
            i += 1
            j += 1
    if i < n1:
        out.extend(p1[i:])
    if j < n2:
        out.extend(p2[j:])
    return ip, tuple(out)


def pack_op(op):
    return [(tuple(sorted((((x << 4) | y), p) for (x, y), p in ps)), c) for ps, c in op]


def comm_2H_int_packed(op_packed, L):
    """Exact Gaussian-integer expansion of 2 * [H_L, op] where H_L = (1/4) sum_<uv> sigma_u.sigma_v."""
    acc = defaultdict(lambda: [0, 0])
    ph_map = ((1, 0), (0, 1), (-1, 0), (0, -1))
    for pstr, (cr, ci) in op_packed:
        bonds = set()
        d_p = {}
        for xy, p in pstr:
            d_p[xy] = p
            x, y = xy >> 4, xy & 15
            for nx, ny in (((x + 1) % L, y), ((x - 1) % L, y), (x, (y + 1) % L), (x, (y - 1) % L)):
                nxy = (nx << 4) | ny
                b = (xy, nxy) if xy < nxy else (nxy, xy)
                bonds.add(b)
        for u, v in bonds:
            pu = d_p.get(u, 0)
            pv = d_p.get(v, 0)
            for a in (1, 2, 3):
                anti = 0
                if pu and pu != a:
                    anti ^= 1
                if pv and pv != a:
                    anti ^= 1
                if anti:
                    ip, prod = mul_pstr_packed(((u, a), (v, a)), pstr)
                    pr, pi = ph_map[ip]
                    acc[prod][0] += pr * cr - pi * ci
                    acc[prod][1] += pr * ci + pi * cr
    return [(k, (v[0], v[1])) for k, v in acc.items() if v[0] or v[1]]


def build_symmetry_tables(L):
    """Precompute fast D4 and translation tables on packed coordinates xy = (x<<4)|y."""
    d4_ops = (
        lambda x, y: (x, y),
        lambda x, y: ((-y) % L, x),
        lambda x, y: ((-x) % L, (-y) % L),
        lambda x, y: (y, (-x) % L),
        lambda x, y: ((-x) % L, y),
        lambda x, y: (x, (-y) % L),
        lambda x, y: (y, x),
        lambda x, y: ((-y) % L, (-x) % L),
    )
    d4_tab = []
    for fn in d4_ops:
        row = [0] * 256
        for x in range(L):
            for y in range(L):
                nx, ny = fn(x, y)
                row[(x << 4) | y] = (nx << 4) | ny
        d4_tab.append(tuple(row))
    d4_tab = tuple(d4_tab)

    sub_tab = [None] * 256
    for ox in range(L):
        for oy in range(L):
            oxy = (ox << 4) | oy
            row = [0] * 256
            for x in range(L):
                sx = (x - ox) % L
                for y in range(L):
                    row[(x << 4) | y] = (sx << 4) | ((y - oy) % L)
            sub_tab[oxy] = tuple(row)
    return d4_tab, tuple(sub_tab)


def canon_pstr_fast(pstr, L, d4_tab, sub_tab):
    """Canonical integer key under T_{L,L} x D4 x S3 (returns None if odd count of X, Y, or Z)."""
    w = len(pstr)
    if w == 0:
        return 0
    c1 = c2 = c3 = 0
    for _, p in pstr:
        if p == 1:
            c1 += 1
        elif p == 2:
            c2 += 1
        else:
            c3 += 1
    if (c1 | c2 | c3) & 1:
        return None
    if w == 2:
        c0 = pstr[0][0]
        c1_ = pstr[1][0]
        dx = ((c1_ >> 4) - (c0 >> 4)) % L
        if dx > L - dx:
            dx = L - dx
        dy = ((c1_ & 15) - (c0 & 15)) % L
        if dy > L - dy:
            dy = L - dy
        if dx > dy:
            dx, dy = dy, dx
        return (2 << 60) | (1 << 50) | ((((dx << 4) | dy) << 2 | 1) << 40)

    best = (1 << 63)
    w_hdr = w << 60
    for d in range(8):
        dt = d4_tab[d]
        r_xy = [dt[xy] for xy, _ in pstr]
        r_p = [p for _, p in pstr]
        for idx0 in range(w):
            st = sub_tab[r_xy[idx0]]
            items = sorted((st[r_xy[i]] << 2) | r_p[i] for i in range(w))
            m1 = m2 = m3 = 0
            nxt = 1
            cand = w_hdr
            sh = 50
            for it in items:
                p = it & 3
                if p == 1:
                    if not m1:
                        m1 = nxt
                        nxt += 1
                    np_ = m1
                elif p == 2:
                    if not m2:
                        m2 = nxt
                        nxt += 1
                    np_ = m2
                else:
                    if not m3:
                        m3 = nxt
                        nxt += 1
                    np_ = m3
                cand |= ((it & ~3) | np_) << sh
                sh -= 10
            if cand < best:
                best = cand
    return best


def so3_reduce_fast(ckey, L, d4_tab, sub_tab, cache):
    """Exact analytic SO(3) reduction for weight 2, 4, 6 canonical keys."""
    res = cache.get(ckey)
    if res is not None:
        return res
    w = ckey >> 60
    if w == 0 or w == 2:
        res = ((ckey, 1),)
        cache[ckey] = res
        return res
    xys = [(ckey >> (50 - 10 * i + 2)) & 0xFF for i in range(w)]
    ps = [(ckey >> (50 - 10 * i)) & 3 for i in range(w)]
    nt = len(set(ps))
    if w == 4:
        if nt == 2:
            res = ((ckey, 1),)
        else:
            acc = defaultdict(int)
            for p1 in (1, 2, 3):
                pnew = tuple((xys[i], 1 if i in (0, p1) else 2) for i in range(4))
                acc[canon_pstr_fast(pnew, L, d4_tab, sub_tab)] += 1
            res = tuple(acc.items())
    elif w == 6:
        if nt == 3:
            res = ((ckey, 1),)
        elif nt == 2:
            c1 = ps.count(1)
            c2 = ps.count(2)
            lbl2 = 1 if c1 == 2 else (2 if c2 == 2 else 3)
            lbl4 = 1 if c1 == 4 else (2 if c2 == 4 else 3)
            idx4 = [i for i in range(6) if ps[i] == lbl4]
            idx2 = [i for i in range(6) if ps[i] == lbl2]
            acc = defaultdict(int)
            a0 = idx4[0]
            for partner in idx4[1:]:
                pnew = [None] * 6
                for i in idx2:
                    pnew[i] = (xys[i], 2)
                for i in idx4:
                    pnew[i] = (xys[i], 1 if i in (a0, partner) else 3)
                acc[canon_pstr_fast(tuple(pnew), L, d4_tab, sub_tab)] += 1
            res = tuple(acc.items())
        else:
            acc = defaultdict(int)
            for p1 in range(1, 6):
                rem4 = [i for i in range(6) if i not in (0, p1)]
                for q1 in rem4[1:]:
                    rem2 = [i for i in rem4 if i not in (rem4[0], q1)]
                    pnew = [None] * 6
                    pnew[0] = (xys[0], 1)
                    pnew[p1] = (xys[p1], 1)
                    pnew[rem4[0]] = (xys[rem4[0]], 2)
                    pnew[q1] = (xys[q1], 2)
                    pnew[rem2[0]] = (xys[rem2[0]], 3)
                    pnew[rem2[1]] = (xys[rem2[1]], 3)
                    acc[canon_pstr_fast(tuple(pnew), L, d4_tab, sub_tab)] += 1
            res = tuple(acc.items())
    else:
        raise ValueError(f"Unexpected weight {w}")
    cache[ckey] = res
    return res


def phase_table_zsqrt(L):
    """Exact integer tables for 2 * exp(2*pi*i*(kx*rx + ky*ry)/L) in Z[sqrt(D), i]."""
    if L == 4:
        D = 2
        cos_a = [2, 0, -2, 0]; cos_b = [0, 0, 0, 0]
        sin_a = [0, 2, 0, -2]; sin_b = [0, 0, 0, 0]
    elif L == 8:
        D = 2
        cos_a = [2, 0, 0, 0, -2, 0, 0, 0]
        cos_b = [0, 1, 0, -1, 0, -1, 0, 1]
        sin_a = [0, 0, 2, 0, 0, 0, -2, 0]
        sin_b = [0, 1, 0, 1, 0, -1, 0, -1]
    elif L == 12:
        D = 3
        cos_a = [2, 0, 1, 0, -1, 0, -2, 0, -1, 0, 1, 0]
        cos_b = [0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1]
        sin_a = [0, 1, 0, 2, 0, 1, 0, -1, 0, -2, 0, -1]
        sin_b = [0, 0, 1, 0, 1, 0, 0, 0, -1, 0, -1, 0]
    else:
        raise ValueError(f"Unsupported exact torus size L={L}")
    ibz = [(kx, ky) for kx in range(L // 2 + 1) for ky in range(kx, L // 2 + 1)]
    n_k = len(ibz)
    CA = np.zeros((n_k, L * L), dtype=np.int64)
    CB = np.zeros((n_k, L * L), dtype=np.int64)
    SA = np.zeros((n_k, L * L), dtype=np.int64)
    SB = np.zeros((n_k, L * L), dtype=np.int64)
    for ki, (kx, ky) in enumerate(ibz):
        for rx in range(L):
            for ry in range(L):
                idx = (kx * rx + ky * ry) % L
                r = rx * L + ry
                CA[ki, r] = cos_a[idx]; CB[ki, r] = cos_b[idx]
                SA[ki, r] = sin_a[idx]; SB[ki, r] = sin_b[idx]
    return D, ibz, CA, CB, SA, SB


def unpack_certificate(compressed):
    raw = lzma.decompress(compressed)
    pos = 0
    L, r2M, r2K, scale_S, n_tri, n_blocks, n_lam = struct.unpack_from("<IIIIIII", raw, pos)
    pos += 28
    triples = raw[pos:pos + n_tri].decode("ascii")
    pos += n_tri
    tag_map = ("M", "K")
    sec_map = ("S0", "S1", "S2")
    V_factors = {}
    for _ in range(n_blocks):
        tag_i, sec_i, kx, ky, is_real, m, r = struct.unpack_from("<BBBBBBB", raw, pos)
        pos += 7
        nb = m * r * 4
        Vr = np.frombuffer(raw, dtype="<i4", count=m * r, offset=pos).reshape(m, r).copy()
        pos += nb
        if is_real:
            Vi = None
        else:
            Vi = np.frombuffer(raw, dtype="<i4", count=m * r, offset=pos).reshape(m, r).copy()
            pos += nb
        V_factors[(tag_map[tag_i], sec_map[sec_i], kx, ky)] = (bool(is_real), Vr, Vi)
    lam_list = []
    for _ in range(n_lam):
        sec_i, a, b, r, li = struct.unpack_from("<BHHHq", raw, pos)
        pos += 15
        lam_list.append((sec_map[sec_i], a, b, r, int(li)))
    assert pos == len(raw), f"Trailing bytes: {pos} != {len(raw)}"
    return L, r2M, r2K, scale_S, tuple(triples), V_factors, lam_list


def verify_moment_lower():
    L, r2M, r2K, scale_S, triples, V_factors, lam_list = unpack_certificate(MOMENT_WITNESS)
    print(f"Verifying exact Z[sqrt(D)] dual certificate on T_{L}x{L} (r2M={r2M}, r2K={r2K}, S={scale_S})...", file=sys.stderr, flush=True)

    sec_M_raw = build_int_ops(L, r2M, triples)
    sec_K_raw = build_int_ops(L, r2K, ())
    sec_M = {s: [pack_op(o) for o in ops] for s, ops in sec_M_raw.items()}
    sec_K = {s: [pack_op(o) for o in ops] for s, ops in sec_K_raw.items()}
    comms_K = {s: [comm_2H_int_packed(o, L) for o in ops] for s, ops in sec_K.items()}

    D, ibz, CA, CB, SA, SB = phase_table_zsqrt(L)
    d4_tab, sub_tab = build_symmetry_tables(L)
    so3_cache = {}
    canon_cache = {}

    def canon_cached(pstr):
        res = canon_cache.get(pstr)
        if res is None and pstr not in canon_cache:
            res = canon_pstr_fast(pstr, L, d4_tab, sub_tab)
            canon_cache[pstr] = res
        return res

    # Exact 2-limb split base 2^31 guarantees zero int64 overflow for all matmuls up to S <= 2^30!
    LIMB_BITS = 31
    LIMB_MASK = (1 << LIMB_BITS) - 1

    factor = {'M': 9999995567730, 'K': 9999998727979}
    stationarity_scale = 9999996681691
    fit_denominator = 10000000000000
    acc_a = defaultdict(int)
    acc_b = defaultdict(int)
    const_a = 0
    const_b = 0

    def split_obj_to_limbs(M_obj):
        # Exact arbitrary-precision Python int matrix -> (lo int64 in [0, 2^31), hi int64)
        # Guard |x| < 2^62 guarantees |hi| < 2^31, so 28 IBZ * 4 * 2^31 < 2^38 << 2^63!
        for x in M_obj.flat:
            assert -(1 << 62) < int(x) < (1 << 62), f"2-limb guard failed: {x}"
        lo = np.fromiter((int(x) & LIMB_MASK for x in M_obj.flat), dtype=np.int64, count=M_obj.size).reshape(M_obj.shape)
        hi = np.fromiter((int(x) >> LIMB_BITS for x in M_obj.flat), dtype=np.int64, count=M_obj.size).reshape(M_obj.shape)
        return lo, hi

    def accumulate_sector(tag, sname, ops_A, ops_B):
        nonlocal const_a, const_b
        m = len(ops_A)
        Wa_lo = np.zeros((L * L, m, m), dtype=np.int64)
        Wa_hi = np.zeros((L * L, m, m), dtype=np.int64)
        Wb_lo = np.zeros((L * L, m, m), dtype=np.int64)
        Wb_hi = np.zeros((L * L, m, m), dtype=np.int64)

        for ki, (kx, ky) in enumerate(ibz):
            key_b = (tag, sname, kx, ky)
            if key_b not in V_factors:
                continue
            is_real, Vr, Vi = V_factors[key_b]
            # Exact arbitrary-precision PSD Gram product X = V V^H (zero overflow possible!)
            Vr_o = Vr.astype(object)
            if is_real:
                Xr_o = Vr_o @ Vr_o.T
                Xr_lo, Xr_hi = split_obj_to_limbs(Xr_o)
                Wa_lo += CA[ki][:, None, None] * Xr_lo[None, :, :]
                Wa_hi += CA[ki][:, None, None] * Xr_hi[None, :, :]
                Wb_lo += CB[ki][:, None, None] * Xr_lo[None, :, :]
                Wb_hi += CB[ki][:, None, None] * Xr_hi[None, :, :]
            else:
                Vi_o = Vi.astype(object)
                Xr_o = Vr_o @ Vr_o.T + Vi_o @ Vi_o.T
                Xi_o = Vi_o @ Vr_o.T - Vr_o @ Vi_o.T
                Xr_lo, Xr_hi = split_obj_to_limbs(Xr_o)
                Xi_lo, Xi_hi = split_obj_to_limbs(Xi_o)
                Wa_lo += CA[ki][:, None, None] * Xr_lo[None, :, :] + SA[ki][:, None, None] * Xi_lo[None, :, :]
                Wa_hi += CA[ki][:, None, None] * Xr_hi[None, :, :] + SA[ki][:, None, None] * Xi_hi[None, :, :]
                Wb_lo += CB[ki][:, None, None] * Xr_lo[None, :, :] + SB[ki][:, None, None] * Xi_lo[None, :, :]
                Wb_hi += CB[ki][:, None, None] * Xr_hi[None, :, :] + SB[ki][:, None, None] * Xi_hi[None, :, :]

        # Re-normalize carry so limbs stay small before operator expansion
        Wa_hi += Wa_lo >> LIMB_BITS; Wa_lo &= LIMB_MASK
        Wb_hi += Wb_lo >> LIMB_BITS; Wb_lo &= LIMB_MASK
        max_limb = max(int(np.max(np.abs(Wa_hi))), int(np.max(np.abs(Wb_hi))), LIMB_MASK)

        # Collect distinct Pauli strings in ops_A and ops_B
        pstr_A_list = []; pstr_A_map = {}
        pstr_B_list = []; pstr_B_map = {}
        for op in ops_A:
            for ps, _ in op:
                if ps not in pstr_A_map:
                    pstr_A_map[ps] = len(pstr_A_list); pstr_A_list.append(ps)
        for op in ops_B:
            for ps, _ in op:
                if ps not in pstr_B_map:
                    pstr_B_map[ps] = len(pstr_B_list); pstr_B_list.append(ps)
        nA = len(pstr_A_list); nB = len(pstr_B_list)
        Ar = np.zeros((m, nA), dtype=np.int64); Ai = np.zeros((m, nA), dtype=np.int64)
        Br = np.zeros((m, nB), dtype=np.int64); Bi = np.zeros((m, nB), dtype=np.int64)
        for a, op in enumerate(ops_A):
            for ps, (re, im) in op:
                u = pstr_A_map[ps]; Ar[a, u] += re; Ai[a, u] -= im  # O_a^dagger
        for b, op in enumerate(ops_B):
            for ps, (re, im) in op:
                v = pstr_B_map[ps]; Br[b, v] += re; Bi[b, v] += im

        # Strict overflow guard on A^T @ W_limb @ B:
        a_l1 = int(np.max(np.sum(np.abs(Ar) + np.abs(Ai), axis=0)))
        b_l1 = int(np.max(np.sum(np.abs(Br) + np.abs(Bi), axis=0)))
        assert a_l1 * b_l1 * max_limb < (1 << 58), "2-limb matmul overflow guard failed!"

        has_Ai = bool(np.any(Ai))
        has_Bi = bool(np.any(Bi))
        ArT = Ar.T; AiT = Ai.T

        def expand_U(W_mat):
            # Returns (U_re, U_im) where U = (Ar + i Ai)^T @ W_mat @ (Br + i Bi)
            T_r = ArT @ W_mat
            U_re = T_r @ Br
            U_im = (T_r @ Bi) if has_Bi else np.zeros((nA, nB), dtype=np.int64)
            if has_Ai:
                T_i = AiT @ W_mat
                if has_Bi:
                    U_re = U_re - (T_i @ Bi)
                U_im = U_im + (T_i @ Br)
            return U_re, U_im

        for r in range(L * L):
            rx, ry = divmod(r, L)
            walo = Wa_lo[r]; wahi = Wa_hi[r]
            wblo = Wb_lo[r]; wbhi = Wb_hi[r]
            if not (np.any(walo) or np.any(wahi) or np.any(wblo) or np.any(wbhi)):
                continue
            Uar_lo, Uai_lo = expand_U(walo)
            Uar_hi, Uai_hi = expand_U(wahi)
            Ubr_lo, Ubi_lo = expand_U(wblo)
            Ubr_hi, Ubi_hi = expand_U(wbhi)

            nz_u, nz_v = np.nonzero(
                (Uar_lo != 0) | (Uar_hi != 0) | (Uai_lo != 0) | (Uai_hi != 0) |
                (Ubr_lo != 0) | (Ubr_hi != 0) | (Ubi_lo != 0) | (Ubi_hi != 0)
            )
            shifted_B = {}
            for u, v in zip(nz_u.tolist(), nz_v.tolist()):
                qb = shifted_B.get(v)
                if qb is None:
                    qb = tuple(sorted(
                        ((((xy >> 4) + rx) % L) << 4 | (((xy & 15) + ry) % L), p)
                        for xy, p in pstr_B_list[v]
                    ))
                    shifted_B[v] = qb
                ip, prod = mul_pstr_packed(pstr_A_list[u], qb)
                # Real part of i^ip * (U_re + i U_im):
                # ip=0 -> +U_re, ip=1 -> -U_im, ip=2 -> -U_re, ip=3 -> +U_im
                if ip == 0:
                    va = int(Uar_lo[u, v]) + (int(Uar_hi[u, v]) << LIMB_BITS)
                    vb = int(Ubr_lo[u, v]) + (int(Ubr_hi[u, v]) << LIMB_BITS)
                elif ip == 1:
                    va = -(int(Uai_lo[u, v]) + (int(Uai_hi[u, v]) << LIMB_BITS))
                    vb = -(int(Ubi_lo[u, v]) + (int(Ubi_hi[u, v]) << LIMB_BITS))
                elif ip == 2:
                    va = -(int(Uar_lo[u, v]) + (int(Uar_hi[u, v]) << LIMB_BITS))
                    vb = -(int(Ubr_lo[u, v]) + (int(Ubr_hi[u, v]) << LIMB_BITS))
                else:
                    va = int(Uai_lo[u, v]) + (int(Uai_hi[u, v]) << LIMB_BITS)
                    vb = int(Ubi_lo[u, v]) + (int(Ubi_hi[u, v]) << LIMB_BITS)
                if va == 0 and vb == 0:
                    continue
                va *= factor[tag]
                vb *= factor[tag]
                ck = canon_cached(prod)
                if ck is None:
                    continue
                if ck == 0:
                    const_a += va
                    const_b += vb
                else:
                    for rk, rc in so3_reduce_fast(ck, L, d4_tab, sub_tab, so3_cache):
                        acc_a[rk] += va * rc
                        acc_b[rk] += vb * rc

    for sname in ("S0", "S1", "S2"):
        accumulate_sector("M", sname, sec_M[sname], sec_M[sname])
        print(f"  Verified M_{sname} (keys={len(acc_a)})", file=sys.stderr, flush=True)
    for sname in ("S0", "S1", "S2"):
        accumulate_sector("K", sname, sec_K[sname], comms_K[sname])
        print(f"  Verified K_{sname} (keys={len(acc_a)})", file=sys.stderr, flush=True)

    # Add exact ground-state K-Hermiticity stationarity terms: lam_i * (K_ab(r) - K_ba(-r)) = 0
    for sname, a, b, r, li in lam_list:
        rx, ry = divmod(r, L)
        mrx, mry = (-rx) % L, (-ry) % L
        for sgn, oa_idx, ob_idx, sx, sy in ((1, a, b, rx, ry), (-1, b, a, mrx, mry)):
            for psA, (ar, ai) in sec_K[sname][oa_idx]:
                ar_c, ai_c = ar, -ai
                for psB, (br, bi) in comms_K[sname][ob_idx]:
                    qb = tuple(sorted(
                        ((((xy >> 4) + sx) % L) << 4 | (((xy & 15) + sy) % L), p)
                        for xy, p in psB
                    ))
                    ip, prod = mul_pstr_packed(psA, qb)
                    cr = ar_c * br - ai_c * bi
                    ci = ar_c * bi + ai_c * br
                    if ip == 0:
                        rp = cr
                    elif ip == 1:
                        rp = -ci
                    elif ip == 2:
                        rp = -cr
                    else:
                        rp = ci
                    val = int(sgn * li * rp) * stationarity_scale
                    if val == 0:
                        continue
                    ck = canon_cached(prod)
                    if ck is None:
                        continue
                    if ck == 0:
                        const_a += val
                    else:
                        for rk, rc in so3_reduce_fast(ck, L, d4_tab, sub_tab, so3_cache):
                            acc_a[rk] += val * rc

    # Objective: epsilon_0 = (3/2) * <sigma_{(0,0)}^x sigma_{(1,0)}^x>, scaled by 2*S^2 -> 3*S^2
    nn_ckey = canon_pstr_fast((((0 << 4) | 0, 1), ((1 << 4) | 0, 1)), L, d4_tab, sub_tab)
    assert nn_ckey == canon_pstr_fast((((0 << 4) | 0, 1), ((0 << 4) | 1, 1)), L, d4_tab, sub_tab)
    obj_nn = 3 * scale_S * scale_S * fit_denominator

    # Rigorous integer enclosure of sqrt(D): p_lo / q < sqrt(D) < p_hi / q
    q = 10 ** 30
    p_lo = math.isqrt(D * q * q)
    p_hi = p_lo + 1
    assert p_lo * p_lo < D * q * q < p_hi * p_hi, "Exact sqrt(D) enclosure failed!"

    all_keys = set(acc_a.keys()) | set(acc_b.keys()) | {nn_ckey}
    const_hi = q * const_a + const_b * (p_hi if const_b >= 0 else p_lo)
    denom = 2 * scale_S * scale_S * q * fit_denominator

    assert L == 12 and D == 3 and scale_S == 1 << 30
    intervals = {}
    for k in all_keys:
        A = (obj_nn if k == nn_ckey else 0) - acc_a[k]
        B = -acc_b[k]
        intervals[k] = (q*A+p_lo*B, q*A+p_hi*B)
    return certify(denom, const_hi, intervals, WEIGHTS)

from itertools import permutations, combinations, product
from functools import lru_cache

def offsets(x, y):
    for a, b in ((x, y), (y, x)):
        for s, t in product((1, -1), repeat=2):
            yield ((s*a) % 12)*16 + ((t*b) % 12)

def displacement(a, b):
    return tuple(sorted(set(offsets(a//16 - b//16, a%16 - b%16))))

def gauge(sites):
    return (-1)**sum(x//16 + x%16 for x in sites)

def rebase(key):
    """All symmetry maps to the least unlabelled support, counted with multiplicity."""
    n = key >> 60
    assert n in (2, 4, 6)
    points = [(key >> (50 - 10*i)) & 1023 for i in range(n)]
    sites = [p >> 2 for p in points]
    assert len(set(sites)) == n and all(s//16 < 12 and s%16 < 12 for s in sites)
    if n == 2:
        return displacement(*sites), None
    best, terms = None, []
    for base in sites:
        for img in zip(*(offsets(s//16 - base//16, s%16 - base%16) for s in sites)):
            shape = tuple(sorted(img))
            if best is None or shape < best:
                best, terms = shape, []
            if shape == best:
                relabel = {}
                word = []
                for i in sorted(range(n), key=img.__getitem__):
                    letter = points[i] & 3
                    word.append(relabel.setdefault(letter, len(relabel)+1))
                assert len(relabel)*2 == n and all(word.count(t)==2 for t in word)
                terms.append(tuple(word))
    return best, terms

def pauli_trace(colors, cycle):
    # Return the power of i in a nonzero normalized trace.
    p = power = 0
    for i in cycle:
        c = colors[i]
        if p and p != c:
            power += 1 if c == p%3 + 1 else -1
        p ^= c
    return None if p else power

def cycles(perm):
    seen = set()
    for i in range(len(perm)):
        if i not in seen:
            orbit = []
            j = i
            while j not in seen:
                seen.add(j)
                orbit.append(j)
                j = perm[j]
            yield orbit

def entry(word, loops):
    exps = [pauli_trace(word, loop) for loop in loops]
    if None in exps:
        return 0
    assert sum(exps)%2 == 0
    return 1 if sum(exps)%4 == 0 else -1

@lru_cache(None)
def signatures(n, words):
    rows = set()
    for perm in permutations(range(n)):
        loops = list(cycles(perm))
        same = tuple(int(any(i in c and j in c for c in loops))
                     for i,j in combinations(range(n),2))
        rows.add((tuple(entry(w, loops) for w in words), same))
    return sorted(rows)

def grouped(data):
    pair = defaultdict(int)
    blocks = defaultdict(lambda: defaultdict(int))
    error = 0
    for key, (x,y) in data.items():
        error += abs(x-y)
        shape, terms = rebase(int(key))
        if terms is None:
            pair[shape] += gauge(shape[:1]) * (x+y)
        else:
            for w in terms:
                blocks[shape][w] += gauge(shape) * (x+y)
    return pair, blocks, error

def instances(blocks):
    for sites, coeffs in sorted(blocks.items()):
        words = tuple(sorted(coeffs))
        rows = signatures(len(sites), words)
        dist = [displacement(a,b) for a,b in combinations(sites,2)]
        mult = sum(tuple(sorted(img))==sites for base in sites
                   for img in zip(*(offsets(s//16-base//16,s%16-base%16) for s in sites)))
        costs = [sum(a*coeffs[w] for a,w in zip(vec,words)) for vec,_ in rows]
        yield sites, dist, costs, [connections for _,connections in rows], mult

def certify(denom, const_hi, data, witness):
    pair, blocks, error = grouped(data)
    local = Fraction(0)
    weights = iter(witness)
    for sites, dist, costs, rows, mult in instances(blocks):
        v = [next(weights)*10**44 for d in dist]
        for d,w in zip(dist,v):
            pair[d] -= w
        least = min(c + mult*sum(a*b for a,b in zip(v,row)) for c,row in zip(costs,rows))
        local += Fraction(least,mult)
    assert next(weights,None) is None
    # For any subset of m opposite-sublattice neighbours, sum(p) <= (m+2)/3.
    # Layer cake on the positive per-neighbour costs charges the extra 2/3 only once.
    peak = max([Fraction(0)] + [Fraction(-a,len(d)) for d,a in pair.items() if gauge(d[:1]) < 0])
    global_min = (sum(min(a,0) for a in pair.values())-2*peak)/3
    print('peak',peak,file=sys.stderr)
    print('keys, supports, orbits:',len(data),len(blocks),len(pair),file=sys.stderr)
    print('local',local,'pairs',global_min,'roundoff',error,file=sys.stderr)
    lower = (-2*const_hi-error+local+global_min)/(2*denom)
    print('exact',lower,file=sys.stderr)
    a = lower * 10**15
    num = a.numerator // a.denominator
    assert -750000000000000 < num < -500000000000000
    return '-0.%015d' % (-num)


# Free rational adjustments, units of 10^44 in the doubled residual numerator.
# Order: increasing packed support tuple, then lexicographic unordered pairs.
WEIGHTS = [
    402731901, 6672944114, 0, 0, 0, 0, 0, 5096836655, 0, 15704891394, 6771401254, 0, 0, 0, 0,
    3966163761, 0, 0, 0, 5096836655, 0, 0, 8323374150, 4177230561, 3990585146, 0, 0, 3066314988, 7108229555, 0,
    0, 486840160, 0, 0, 524660902, 2113493852, 0, 2273381940, 1827635768, 2850400495, 3328851704, 0, 0, 2676337537, 0,
    0, 1321816250, 2460686520, 0, 0, 1709492053, 0, 1526584581, 460046477, 0, 1837455748, 0, 2501588414, 0, 0,
    0, 10572801913, 3541869442, 3111793719, 5782732517, 3610409519, 0, 0, 5880987325, 0, 2807034640, 0, 1881820696, 0, 1134753667,
    242355160, 0, 2479305241, 4621847435, 5040571443, 0, 0, 0, 878471966, 0, 0, 2675487157, 810636891, 1159014161, 0,
    0, 348377270, 0, 2593171171, 0, 0, 0, 0, 565803186, 0, 1147237774, 0, 2395978572, 2564677162, 1402418874,
    2937543843, 2028104600, 1094015491, 886805901, 2332761722, 307751432, 0, 2602332451, 0, 0, 0, 0, 0, 2251743920, 1309956769,
    2640549016, 3835790553, 0, 3386960412, 1208993225, 0, 580583426, 0, 0, 0, 0, 0, 1992993677, 1412410251, 3835367630,
    0, 0, 2422957379, 0, 0, 0, 390374062, 0, 378936854, 0, 0, 0, 1918014169, 4739883808, 898451002,
    635045043, 1595814270, 0, 2473232868, 2058629635, 2305736936, 0, 455597416, 1567086583, 0, 0, 1908103467, 1315555982, 4718618128, 756511046,
    0, 1743122139, 0, 318162455, 0, 2938363348, 268646673, 610129482, 2078586039, 837426850, 266190984, 18615877, 0, 0, 0,
    447976115, 0, 0, 855215905, 227297368, 1208043229, 0, 2143329827, 3338065163, 280948861, 783344866, 0, 4413937582, 0, 0,
    0, 0, 0, 1163473225, 0, 0, 0, 3520766268, 268442316, 0, 0, 1066365612, 0, 2691831156, 12426680844,
    4988960680, 7826258780, 0, 12372695190, 0, 2297129524, 6048833545, 11028602400, 8190277504, 0, 0, 0, 0, 1774702617, 4524027722,
    2664955369, 3167029413, 0, 4452572107, 292044846, 0, 3181402537, 2244951293, 2561215994, 0, 0, 0, 0, 1254895392, 13356075489,
    0, 13949761805, 0, 3514308645, 0, 0, 7532194996, 10527958377, 0, 0, 2991211012, 0, 0, 0, 0,
    1986475006, 289468797, 0, 0, 210838539, 2299473520, 4031753863, 2095085561, 0, 2109505549, 0, 0, 1073911718, 1425658594, 4941335286,
    339789354, 3004837590, 330809808, 6343272061, 0, 0, 2951883859, 0, 4850873846, 0, 411021439, 0, 0, 0, 3894292220,
    4034711019, 0, 0, 5220387313, 0, 790900254, 0, 600490598, 2315123898, 1693600093, 1161470365, 286417775, 0, 1975885744, 7883482291,
    214016979, 214016979, 0, 0, 3837412616, 3837412616, 0, 5172925597, 5172925597, 0, 0, 3196307959, 0, 338782181, 1435763221,
    0, 0, 110685807, 0, 0, 0, 0, 11098352674, 0, 6479542417, 1097238881, 4305367701, 0, 2174174715, 1302088289,
    0, 2947666961, 0, 0, 6407739804, 3783786542, 7017923283, 6532895216, 0, 17752926004, 0, 1528486422, 6991688517, 0, 11157203661,
    0, 0, 0, 0, 3488520173, 5487480712, 0, 5168596603, 729413933, 0, 0, 0, 5051063316, 0, 4428656568,
    0, 1012641089, 0, 0, 2294586413, 1396134898, 2667360085, 0, 0, 0, 1455477543, 654746962, 6335314119, 13480145345, 151674211,
    2998843259, 0, 0, 0, 3212122007, 3789945131, 0, 3069103817, 0, 0, 998586026, 7564547028, 4070397765, 823194662, 10264135926,
    0, 998029557, 0, 0, 3233732836, 2088307825, 1160189357, 7588651115, 0, 6980336599, 0, 214124991, 102226647, 0, 2017508997,
    0, 2771744196, 0, 0, 1528535193, 1892738492, 100312683, 0, 0, 723309707, 0, 0, 480755467, 100312683, 0,
    0, 0, 0, 0, 1257026195, 0, 0, 0, 0, 0, 0, 4448530934, 15710236348, 4094703947, 0,
    3185113727, 0, 18895350075, 3255922533, 0, 0, 0, 0, 0, 164757910, 4122108271, 1063447350, 4683228088, 998913824, 0,
    0, 941846240, 3802952552, 472886339, 9930709023, 6177982366, 0, 0, 245191522, 0, 0, 1411691592, 0, 5144580216, 0,
    1666309212, 11260377252, 4619937744, 9608268400, 1080090856, 7555631890, 0, 3309688631, 0, 0, 4096712753, 1970816631, 2493582965, 0, 0,
    5028227900, 2022496038, 0, 9618186304, 2558294034, 1070719213, 369777211, 0, 0, 0, 0, 6415705078, 6013012821, 1779596935, 0,
    8483677259, 0, 22212767506, 8416541303, 347958408, 1499555279, 0, 4892504938, 0, 0, 2083791601, 2103321102, 7271315013, 2650311578, 0,
    2933109979, 0, 665204205, 3545875674, 0, 3986249452, 0, 0, 0, 0, 0, 2672236102, 0, 0, 0,
    0, 0, 921306733, 6410733011, 4103228596, 5024535329, 0, 0, 0, 0, 1596297987, 0, 0, 0, 0,
    0, 1613315855, 5883770735, 5471897704, 5470533118, 0, 2487908366, 3207382608, 0, 3941584247, 0, 0, 3894661889, 0, 0,
    0, 0, 8889142554, 0, 6788789832, 0, 9641642886, 0, 0, 2552541410, 0, 452188688, 0, 325832582, 0,
    0, 0, 2620232846, 0, 0, 0, 3485175744, 3388336597, 3388336597, 2620232846, 0, 0, 0, 0, 0,
    0, 6695960882, 38274030387, 0, 0, 0, 0, 1245766445, 0, 0, 0, 0, 902018945, 0, 1308062723,
    996024899, 0, 0, 0, 0, 406043778, 1065732278, 2369202499, 0, 2693562716, 0, 0, 0, 0, 0,
    741367794, 0, 4422825467, 0, 0, 1627834704, 1322588348, 471516810, 1322588348, 1102163383, 0, 0, 0, 0, 1436644914,
    305336572, 471516810, 509083301, 0, 0, 0, 0, 66574899, 188279732, 0, 2155959898, 502828107, 0, 0, 609865884,
    2666207240, 2785598849, 997850535, 0, 271746806, 0, 0, 753918052, 0, 0, 648382741, 0, 0, 0, 0,
    1892355198, 648382741, 1019134881, 0, 1892355198, 1010909896, 0, 3274172965, 0, 1947893745, 4891811100, 0, 0, 0, 3002852092,
    0, 359612858, 1240337425, 581125971, 0, 1981771753, 0, 1255328183, 0, 0, 1387164168, 0, 5696997476, 195022057, 0,
    2762917444, 0, 0, 1558320929, 4715286531, 0, 1456734979, 3965580943, 0, 0, 2911039256, 0, 0, 5833188593, 2447245266,
    4574033408, 149503852, 3148205949, 0, 119988373, 2717236582, 0, 1583250602, 0, 0, 0, 0, 0, 6352918598, 1074053836,
    94111617, 0, 0, 4723452595, 5013023067, 921554454, 0, 366633796, 0, 0, 0, 0, 0, 4188430331, 1983477976,
    3492431516, 118340253, 1350838114, 0, 4990935444, 0, 0, 2403583155, 0, 2727696180, 1186132898, 0, 0, 5193559135, 1246810252,
    0, 5793348842, 718337028, 0, 0, 1013940082, 0, 1278856612, 3569098580, 0, 1046233464, 140320642, 2558521527, 2694717465, 898454212,
    3048694863, 1162893665, 2881833920, 0, 400911613, 0, 0, 1794936171, 0, 1518268321, 1118113145, 0, 0, 0, 0,
    0, 1179761432, 1046447184, 242988054, 812091545, 205844179, 4183359733, 0, 0, 4716507027, 3894518599, 0, 7507925505, 0, 857243222,
    0, 1178599228, 0, 0, 9742317127, 0, 0, 218720638, 0, 2459582904, 2318047635, 192135583, 1333839326, 0, 2568644761,
    1858946998, 1119645220, 4686390275, 0, 0, 0, 0, 249699509, 0, 0, 0, 0, 0, 4614177765, 0,
    0, 0, 3448052783, 0, 5221449288, 10157062041, 0, 5088460621, 0, 0, 6573894357, 8074554514, 3114585489, 5221449288, 10157062041,
    0, 0, 0, 0, 4703541149, 2411411405, 6296569737, 2211525306, 0, 5539683934, 0, 0, 0, 1696084869, 3598469315,
    0, 0, 0, 0, 9229622486, 2570589157, 353774706, 2100924748, 0, 0, 0, 0, 5061949458, 0, 4698048322,
    0, 0, 0, 436840980, 0, 0, 3432070068, 3491338042, 0, 1780669281, 5864622456, 6473153723, 6217860156, 0, 0,
    3336950712, 0, 0, 0, 198637864, 135426244, 2963112400, 270419132, 0, 2539518523, 3431514506, 5778446540, 0, 225609049, 0,
    0, 894314227, 0, 0, 0, 8471904136, 10517967016, 6098963597, 0, 0, 102103215, 0, 391584175, 0, 0,
    3673000824, 0, 0, 0, 3797798918, 8111030979, 0, 0, 13643413, 2517580108, 1057615617, 0, 4381028122, 452775201, 0,
    1150439267, 0, 471100853, 2518159550, 0, 6905488899, 2542786428, 0, 0, 0, 0, 0, 341613493, 2550936952, 0,
    4722845969, 3102625384, 0, 0, 5132136089, 3383963172, 0, 0, 927590572, 0, 5584057105, 7536629476, 5350019968, 11549605470, 0,
    4524221503, 0, 0, 8380415186, 0, 7512183456, 0, 0, 0, 192247756, 1828370872, 5039302961, 2184860167, 1512392027, 0,
    1976900184, 248779955, 0, 0, 2386085207, 229274289, 0, 553575462, 1029281703, 1021199458, 1923333749, 6815305728, 934217414, 7994775341, 0,
    4920291328, 0, 2484541211, 0, 652734129, 339693098, 0, 0, 680814808, 0, 0, 3058399882, 1096564661, 0, 0,
    6473202169, 4282640274, 0, 114974832, 0, 0, 0, 3261370605, 0, 0, 0, 935591752, 0, 0, 140025859,
    1331346947, 3866264674, 3882299203, 3727167373, 8991848361, 0, 4195987280, 2272757654, 0, 0, 7521404113, 3341451363, 0, 0, 0,
    0, 0, 324943839, 210977773, 1240128610, 0, 4626357219, 2462646393, 2553134360, 0, 4786861564, 0, 0, 0, 1711527799,
    0, 5996769083, 370399082, 11471278159, 0, 0, 7818960668, 0, 0, 2167269778, 0, 3924527333, 0, 5767798097, 0,
    0, 297287211, 2717031440, 6000519598, 0, 0, 504825921, 0, 3515337890, 990499181, 674587465, 0, 3525146698, 0, 0,
    0, 0, 4044711831, 0, 2401577724, 0, 5246079328, 0, 5505195868, 0, 0, 1263079910, 0, 4971601495, 0,
    0, 3511136673, 4270240341, 0, 9366773557, 0, 0, 0, 6544608998, 6705478052, 15333959418, 14295722902, 0, 1194495109, 0,
    0, 615855545, 0, 0, 0, 916537109, 0, 1668164065, 4939658051, 2685236959, 857492983, 0, 8008019482, 0, 1017072895,
    7144792256, 0, 4939658051, 0, 0, 0, 0, 6738008323, 1580824744, 1564958291, 4981365892, 0, 5782034954, 0, 0,
    1529079822, 3750330415, 6615424907, 0, 0, 452090818, 0, 5951356346, 4659683698, 0, 1743103540, 0, 601483750, 0, 0,
    1460637418, 853440446, 272786806, 0, 0, 0, 0, 7492232546, 11749762163, 6750912873, 4744235594, 0, 0, 665255176, 0,
    6134223105, 0, 0, 3503663404, 0, 0, 0, 4772859093, 5576175431, 8448618388, 6752355741, 0, 4654928260, 0, 0,
    3902300964, 0, 2709308318, 0, 3778995770, 0, 0, 0, 0, 2214145121, 10081701254, 0, 1199135455, 2082003474, 2301624919,
    7085708958, 4503469919, 1432821569, 0, 0, 794147296, 0, 0, 0, 0, 0, 0, 0, 2246997138, 12956420287,
    7013424397, 10511954063, 0, 0, 2922018389, 0, 9837158572, 3120539033, 0, 529493519, 0, 0, 0, 771719345, 4768319304,
    0, 3479466312, 0, 0, 0, 6901721352, 4907827900, 0, 3618974907, 0, 0, 0, 0, 0, 2057049540,
    0, 0, 3413405486, 0, 0, 869360885, 0, 0, 0, 5449332262, 555013272, 5449332262, 0, 0, 0,
    0, 4052019467, 0, 0, 3871089343, 4383034424, 787188603, 1693455133, 0, 4206233445, 511945081, 0, 9608215582, 1693455133, 0,
    0, 0, 0, 0, 1713489254, 2031594587, 3103522303, 2886530563, 710538385, 0, 97855759, 916602399, 0, 1178241942, 148637532,
    122991429, 0, 2287399684, 3005391201, 1237258304, 4203782418, 1905543125, 0, 1099036488, 1860353916, 0, 214656701, 1581182383, 541319411, 0,
    0, 5059924848, 739677572, 0, 13752359118, 0, 1131431813, 3285633956, 0, 0, 0, 0, 1131431813, 8578896866, 8433042301,
    0, 0, 0, 0, 490525607, 1891485691, 2615281753, 0, 0, 841487601, 1220939274, 1697531210, 3467598278, 0, 0,
    0, 0, 0, 0, 3691003774, 0, 0, 3511103279, 0, 53507941, 0, 0, 377900507, 815449928, 3473004697,
    0, 637854886, 0, 0, 1528343151, 4621825659, 0, 3391153227, 0, 1261362013, 0, 0, 2287090949, 1314544772, 0,
    0, 0, 0, 0, 0, 990147258, 1726683955, 3127322702, 0, 0, 0, 0, 4548924211, 0, 3332783352,
    0, 0, 0, 0, 5101912572, 788523780, 0, 0, 788523780, 0, 1965992944, 0, 2462323667, 2353417020, 1236238377,
    0, 0, 59304338, 955367996, 1445838721, 3214608543, 4503691650, 0, 0, 0, 3022349668, 1307256609, 0, 0, 68531379,
    0, 2155983024, 5428171064, 3279160729, 3666160999, 0, 2926997655, 0, 0, 33436932, 1836019417, 1882930345, 0, 0, 0,
    125246983, 1639311142, 2752284131, 3894961902, 2966548029, 0, 0, 201731587, 650324103, 13498333, 0, 1484613839, 0, 0, 834544198,
    522824857, 1143338295, 4705246671, 2401629277, 1200119348, 0, 5288337845, 0, 1599533392, 9731730210, 0, 3861981317, 0, 0, 0,
    0, 0, 1900960720, 838529674, 3235038622, 0, 1119556186, 1083632497, 127467449, 5269420221, 0, 0, 0, 0, 217354252,
    0, 1522508756, 6048557086, 0, 1060564202, 0, 0, 6198683788, 91529059, 7271339867, 3361643687, 3474807046, 0, 211879084, 0,
    0, 999018465, 680282130, 0, 0, 63212213, 0, 9880935732, 2271439124, 3522332712, 3159523512, 0, 687233377, 0, 0,
    4441275231, 0, 2271439124, 0, 0, 0, 0, 2872963372, 2079685868, 1935035544, 593807321, 0, 3235582706, 0, 403953361,
    2192144315, 1989329963, 3648678216, 0, 0, 0, 0, 9715120149, 4793506582, 5503302212, 0, 0, 0, 0, 0,
    492568657, 0, 803701933, 0, 2762552028, 0, 0, 0, 10537557135, 0, 0, 1448225345, 1302532785, 9192724748, 6189531558,
    2947155954, 3149224895, 2310427197, 444355795, 0, 0, 0, 800015822, 2239935382, 558759802, 1409884730, 0, 2283017658, 0, 0,
    2952493297, 0, 2009261525, 0, 7016231185, 0, 0, 5374769515, 1954045846, 0, 11870988194, 0, 5685179302, 0, 1275475212,
    0, 1773272793, 10811767017, 0, 0, 0, 0, 290390150, 346144489, 0, 0, 0, 0, 3303231570, 5470744579,
    3220693688, 3961275374, 0, 6702506212, 0, 0, 6662420767, 0, 5470744579, 0, 82537881, 0, 0, 2477486060, 4033529127,
    290200278, 2209572349, 0, 5300439285, 0, 0, 6007525783, 0, 3522971981, 0, 0, 0, 0, 2854068618, 4498319845,
    5891755978, 6561877553, 0, 0, 2045790542, 5496078856, 4555511922, 1717340576, 1448935393, 0, 0, 0, 0, 1919006746, 2018791392,
    3835144577, 655904573, 0, 1379076919, 0, 0, 2713621937, 0, 526654519, 2232856699, 0, 0, 347033897, 1319338364, 1340169529,
    0, 1944787624, 0, 4569900930, 376838693, 904143371, 6434990981, 0, 5692714340, 0, 1891147237, 0, 0, 3285558602, 15109286458,
    0, 19414091890, 0, 3507770981, 0, 3548291664, 2061843529, 15195025963, 3185729455, 0, 0, 0, 0, 1248815154, 0,
    0, 0, 2037734907, 0, 0, 7687472829, 4146249181, 0, 0, 4146249181, 472574760, 4146249181, 3592972948, 4146249181, 0,
    0, 0, 0, 0, 5091984836, 0, 12394673629, 14875923743, 0, 0, 1209230605, 0, 981259385, 0, 9860108070,
    0, 0, 0, 0, 0, 0, 951711564, 4218645740, 0, 0, 1783816661, 11305731796, 0, 0, 6928603550,
    0, 5898263478, 0, 0, 0, 15920142450, 19936719075, 4461034593, 0, 3643025482, 4087483449, 0, 51284032, 0, 9000439133,
    2563303876, 0, 0, 0, 2380535101, 6144609962, 7860394380, 3511965732, 0, 5254061895, 0, 0, 5705758058, 0, 2566067825,
    0, 0, 0, 0, 3184148495, 4584385195, 2466054365, 4552023714, 0, 0, 0, 3524831659, 5907736300, 0, 2105282155,
    0, 1168854068, 0, 0, 0, 424312700, 0, 0, 424312700, 0, 3050319572, 983628544, 0, 0, 0,
    8351082555, 2140455242, 0, 0, 4911938625, 5199593423, 2266335285, 0, 0, 0, 0, 16872464034, 0, 0, 0,
    1883343601, 2274726754, 4022287226, 16872464034, 0, 0, 0, 0, 0, 0, 2189525954, 563868136, 0, 0, 573004343,
    0, 408703363, 0, 0, 0, 0, 2728711770, 713924485, 5757216853, 0, 3028505083, 3028505083, 0, 3137415133, 0,
    0, 0, 137443962, 2205752708, 0, 0, 1613898494, 4838545269, 5571146360, 870045053, 847055957, 600092351, 0, 0, 1186709548,
    0, 4376379108, 4629610455, 4316655113, 3175573005, 0, 0, 0, 4464994594, 9056368435, 4003301638, 1765177368, 68160186, 0, 0,
    0, 0, 6806022327, 0, 2005984856, 0, 0, 0, 0, 5056682694, 0, 9207919890, 0, 3251834774, 0,
    0, 4202396117, 2621551822, 1155041157, 4744718860, 0, 1697363900, 5408850502, 7037325606, 0, 7484386731, 8456205462, 0, 0, 0,
    0, 8700277260, 3167603009, 9193464310, 10669075126, 0, 0, 0, 0, 5431118121, 0, 0, 0, 0, 0,
    0, 0, 553038191, 3623459587, 2294357527, 0, 8016803179, 0, 0, 10044643422, 0, 5994376197, 0, 0, 0,
    0, 0, 0, 1351025251, 4217674909, 0, 3932241437, 0, 1740956645, 2869694792, 4997008863, 5861884641, 0, 4517610875, 0,
    0, 4687616349, 8386117673, 9068440066, 0, 0, 6281159294, 0, 2161446600, 3563964302, 1129656789, 3064570007, 0, 0, 0,
    0, 818515333, 0, 0, 0, 0, 2512709116, 587785980, 3861850334, 5297965702, 0, 0, 0, 4324288238, 0,
    562900231, 5259627599, 1408831743, 3301827759, 0, 0, 0, 384654698, 0, 0, 0, 0, 0, 6302751555, 0,
    4302001175, 6370738416, 0, 1634576864, 3888010282, 5936578039, 3958579468, 0, 649115898, 0, 7288212522, 0, 0, 4137557233, 9908232979,
    7258482109, 632832611, 0, 4073867298, 0, 51473036, 4717012825, 450175717, 3839111998, 0, 0, 0, 0, 4252797007, 5792598291,
    9003912839, 4816957387, 0, 558409820, 2204104594, 0, 550618187, 0, 3169149594, 0, 2871405809, 0, 0, 1505650132, 830866423,
    10878791758, 0, 0, 706641067, 0, 978270713, 19808922, 3968108632, 205453873, 178104538, 0, 0, 0, 1910951264, 6034343080,
    4326321239, 1845000477, 0, 10355598660, 0, 3680532934, 2279752116, 2369609295, 11413705628, 0, 949840252, 0, 0, 0, 0,
    0, 0, 0, 0, 9218352234, 12521653751, 4142955799, 11300247946, 0, 0, 0, 0, 7981909531, 103293590, 1014103456,
    0, 1268439931, 0, 0, 2229490897, 0, 824038407, 4169574769, 0, 3841312791, 0, 1736530885, 0, 3026732027, 0,
    0, 0, 0, 0, 12631746070, 0, 0, 3753353785, 0, 8382750263, 0, 7861290873, 5740108244, 1702293434, 2857745298,
    0, 4539427849, 0, 0, 221940921, 4221955397, 920193252, 9965740254, 0, 2618988190, 6775064128, 0, 4155607505, 802923191, 5128831610,
    0, 0, 0, 1721801398, 7529738142, 2202786871, 6143838397, 3180135134, 0, 0, 1681230552, 0, 0, 0, 12087762195,
    0, 3204432084, 0, 0, 0, 0, 0, 0, 0, 0, 912478655, 6236336228, 4703328966, 4559205316, 0,
    0, 0, 0, 2791661944, 0, 2445485918, 0, 0, 0, 0, 5050004625, 8197908287, 2552756283, 4702076828, 0,
    252955364, 1300492839, 2552031319, 7413738810, 893258601, 0, 0, 0, 0, 0, 2706897213, 1613649496, 2865115243, 218655247, 0,
    8370269830, 0, 1591810393, 6287761019, 4011546680, 3671436897, 0, 0, 0, 0, 5012883187, 4141201376, 2468365429, 37243385, 0,
    2408257876, 236635915, 0, 5843153728, 0, 0, 8466273998, 0, 0, 3640352006, 4541570506, 7829150943, 3763736946, 7173128835, 0,
    7062880062, 0, 0, 0, 0, 8341627035, 0, 0, 0, 0, 1525549362, 10407738052, 0, 5626147772, 0,
    2963901535, 0, 0, 5364633677, 2963901535, 0, 0, 0, 0, 0, 33975342, 0, 0, 0, 0,
    0, 14761994996, 0, 0, 1315713757, 0, 2656542543, 998318141, 856051636, 1315713757, 1800490907, 4011934966, 0, 2855984398, 0,
    0, 5607831490, 1922374738, 1588856829, 6673845722, 0, 5327362858, 0, 0, 0, 2619993971, 1195167622, 0, 0, 1997085181,
    0, 4527450564, 7561375979, 0, 2175037704, 0, 9478522318, 2526342438, 0, 6172122831, 6858558869, 0, 0, 7038113820, 0,
    0, 5675151715, 6763998354, 0, 4212209221, 0, 1086975058, 0, 1697101664, 8899732909, 4431525667, 0, 0, 0, 0,
    0, 1174491911, 4354336264, 1046641444, 6482276802, 0, 2429057227, 0, 0, 4951112636, 0, 9895534264, 0, 2252799538, 0,
    0, 1143339520, 0, 407875114, 3602853537, 0, 10192190106, 0, 1842620897, 2970223364, 794230075, 952329425, 0, 0, 0,
    0, 250232901, 0, 0, 0, 0, 0, 0, 18101029875, 2050821549, 3400214925, 0, 2290547561, 7137376503, 0,
    21572174885, 7173426725, 0, 4427044908, 0, 0, 0, 3941273150, 0, 0, 2935774335, 0, 8963123970, 0, 4013451942,
    0, 0, 2935774335, 0, 0, 245863110, 0, 466996433, 405500037, 0, 0, 641514502, 253665703, 1854146559, 0,
    1017055064, 3094704929, 0, 2600819954, 0, 2316991854, 2093488549, 1300883164, 0, 0, 0, 253665703, 0, 1982418897, 1982418897,
    1738901494, 645601886, 0, 2783788746, 0, 977758297, 12509626252, 645601886, 2387651681, 0, 0, 0, 0, 0, 8706711927,
    5664588984, 9843035448, 0, 6253599960, 5554639777, 0, 0, 0, 7891225295, 0, 0, 1722275006, 0, 1221569042, 9351652700,
    3552414926, 2991401123, 0, 402679296, 0, 0, 9179041953, 0, 5753984877, 0, 0, 0, 0, 0, 6949974746,
    10276845176, 13969696190, 0, 818831430, 5262932904, 0, 10276845176, 735954317, 0, 5262932904, 0, 0, 0, 2291928255, 0,
    5589420219, 0, 0, 887971904, 0, 4330228641, 0, 4281038137, 1070687752, 0, 0, 1184397383, 0, 0, 3418635587,
    8650507828, 16709312038, 0, 3178923127, 4670363243, 1615818772, 14684546295, 0, 9974977962, 0, 0, 0, 0, 3131323948, 10468633757,
    0, 10224450302, 0, 3282231555, 0, 0, 2144102006, 7265427008, 3476862721, 0, 0, 0, 0, 839216474, 3227256772,
    1146283627, 10113210310, 0, 2924694412, 0, 0, 5091102518, 1589621529, 0, 1100186515, 87485849, 0, 0, 1310686143, 0,
    0, 0, 0, 0, 2104833105, 8370149433, 4475052034, 0, 0, 25555007, 9818948726, 0, 7216984562, 1836116609, 7074144256,
    0, 0, 0, 0, 0, 271614248, 0, 0, 515252280, 0, 1822033036, 7351326591, 0, 5299214259, 0,
    1836072540, 0, 0, 11242671700, 1836072540, 3029881942, 0, 0, 0, 0, 2905688585, 5748747201, 10365881903, 1370921984, 0,
    9170915355, 0, 0, 0, 8285370842, 4640482217, 0, 0, 0, 0, 0, 2052532022, 0, 1492729615, 0,
    4014186102, 0, 8355795574, 2377342071, 7394562451, 2082519690, 0, 4512122119, 0, 0, 5940053582, 974082477, 4379456679, 0, 0,
    0, 9128114995, 0, 2454750852, 16376273828, 0, 6206925110, 0, 0, 0, 0, 7995525489, 8396026672, 2652993659, 0,
    0, 0, 7850871276, 7134395979, 0, 3463140195, 0, 3138556682, 0, 0, 0, 0, 0, 0, 0,
    0, 7498962491, 3076933363, 8710688549, 3072579873, 0, 3272592560, 1186211706, 1375325574, 11582191328, 0, 1681756384, 0, 0, 0,
    0, 0, 10374840041, 17447742501, 6261789018, 0, 9491982375, 0, 5780701993, 0, 0, 2658701408, 0, 0, 0,
    0, 16815825999, 5066585387, 1309711616, 4679142684, 0, 17562890482, 0, 11846823308, 1168493876, 0, 394848255, 0, 7483405213, 0,
    0, 7292924123, 0, 1487601275, 8297596953, 2007164218, 791375903, 3195641642, 3785721193, 4053153632, 1046488983, 861395250, 0, 0, 0,
    0, 4397627463, 6374042383, 12776112794, 4315108753, 0, 150360768, 0, 1798523003, 5198649317, 0, 6495760616, 0, 0, 0,
    0, 1094659721, 0, 0, 0, 0, 2660266080, 641447910, 4620038310, 657074183, 708648065, 0, 0, 2952566656, 133913873,
    1760459983, 5715269895, 1959772230, 0, 118287600, 0, 0, 1576787584, 1906620333, 4915948207, 497397306, 0, 0, 4616627238, 0,
    338715423, 5370871529, 3342376311, 0, 0, 1096162381, 0, 507118264, 3150444804, 6190380821, 5540116009, 0, 4429584817, 5672003662, 0,
    0, 6767096952, 702530461, 0, 0, 0, 0, 3900850281, 7271290626, 7612489064, 2637359765, 0, 2083410406, 0, 0,
    7675499885, 0, 96150038, 1224626430, 0, 0, 0, 0, 405676711, 4822275429, 0, 0, 2350408336, 0, 8404768808,
    11741536342, 1207185390, 12764360652, 0, 0, 1927960339, 0, 1531935142, 2974865553, 0, 0, 0, 0, 0, 0,
    13060052064, 20416319165, 0, 8206473994, 0, 13060052064, 0, 13060052064, 7606769948, 0, 0, 4853578070, 0, 583813693, 2085390883,
    3013225789, 1346744446, 0, 1041465982, 6682526961, 0, 2436301259, 4036503694, 867561217, 0, 43935819, 2665032967, 0, 7852324985, 12299389180,
    586891044, 25099033578, 0, 20397358215, 0, 0, 12945811742, 0, 21387073468, 0, 2368641504, 0, 0, 0, 1811209935,
    2417323445, 6188489825, 0, 5204129852, 5460750127, 0, 8541945348, 933183908, 3706495289, 42959729, 0, 0, 0, 0, 4331280208,
    5651337921, 0, 0, 8091872394, 0, 4951979064, 6010811629, 4024233667, 933639889, 0, 478499238, 0, 0, 4444548829, 2942781870,
    0, 6666365056, 1601591946, 3020949371, 0, 2163975619, 0, 2458565698, 4544373816, 0, 3061670884, 0, 0, 0, 1528854337,
    0, 0, 1528854337, 0, 885287665, 2926844156, 16505217585, 65500288, 0, 10288964750, 1092983609, 4007432715, 1679314701, 9630297389, 1783189388,
    0, 0, 0, 0, 0, 4716354441, 0, 4963606431, 0, 0, 0, 5784734487, 4716354441, 747760045, 5711366476,
    0, 15464695359, 0, 0, 444219274, 690062846, 0, 0, 0, 0, 0, 620046362, 9566680313, 0, 0,
    14691495419, 4754729221, 5124815105, 0, 0, 3334860130, 0, 7463065668, 0, 0, 0, 0, 0, 0, 3550926860,
    2105128979, 2717710207, 0, 0, 2803629865, 1896761704, 0, 0, 144459708, 0, 0, 13704697166, 6555451447, 0, 0,
    7740874472, 2812067247, 2480381919, 1855990250, 0, 7457236675, 0, 0, 0, 0, 3424693921, 9165809044, 0, 6068349373, 94089183,
    5188449189, 0, 177893557, 4148349193, 6168489016, 356174620, 0, 0, 0, 2842253781, 384793821, 0, 7631335598, 0, 931999813,
    2287210136, 8327934889, 4260557199, 4439694596, 8122278465, 0, 3021391178, 0, 0, 0, 0, 37631079, 5115869936, 12678868, 0,
    8458099000, 0, 4808475875, 4546824748, 5404434283, 3662180232, 0, 0, 4249022097, 0, 0, 399740705, 4547885839, 9372069197, 0,
    3356188987, 0, 3479427255, 3468369354, 0, 4642755461, 0, 18346001995, 0, 0, 0, 10810363837, 2657111436, 0, 0,
    14334068643, 0, 9735747108, 4761350530, 1858517898, 2885121535, 0, 0, 0, 0, 1303134423, 3301732227, 0, 4800023569, 0,
    0, 0, 11099398393, 5401913996, 1405301304, 6803418796, 0, 3818929073, 0, 0, 618222085, 0, 0, 0, 0,
    0, 5107125929, 10235839266, 6701331138, 18531227745, 0, 2814214828, 0, 6333206619, 6961708206, 0, 9273937741, 0, 0, 0,
    0, 1491724933, 0, 0, 0, 0, 1481060774, 0, 3691400646, 0, 3585525749, 0, 8386088575, 0, 4570813455,
    2212879910, 2334214345, 2210339872, 0, 1399271801, 0, 0, 709276537, 1870210520, 7809485130, 3633069143, 0, 1194947870, 3274584778, 0,
    3595386737, 6156640072, 1166094606, 0, 0, 0, 1370439024, 1001561556, 3615244071, 1751500988, 2977721616, 0, 2256797067, 0, 3066349231,
    6221866810, 407168011, 0, 0, 0, 0, 0, 4128740462, 4090645376, 0, 5996284535, 0, 3579123903, 0, 0,
    8181152592, 2312391096, 1642054478, 0, 0, 0, 0, 3647884639, 1059815007, 0, 12348961503, 0, 845360840, 2948189001, 0,
    5443750973, 0, 4151853768, 0, 0, 0, 0, 3616460026, 0, 0, 0, 0, 0, 0, 835409465,
    0, 459615718, 0, 5930198494, 1472186750, 4787482737, 0, 2498508435, 6594710546, 0, 3759307564, 974559081, 0, 3571437444, 1517833920,
    6137709106, 1966929307, 850990075, 3754537955, 0, 0, 5501403223, 604291187, 6659261249, 0, 0, 0, 0, 0, 14554786239,
    4000275032, 1343005901, 0, 839774488, 2653133432, 4619267061, 8188889372, 0, 6401868727, 0, 0, 0, 0, 808879867, 232490376,
    1113664578, 0, 0, 3010763150, 9841435558, 0, 2809591148, 10418361204, 2930543502, 3225377725, 0, 0, 0, 12663300214, 0,
    24659518084, 3049165512, 0, 4843317056, 524603597, 18162300543, 3575471728, 0, 0, 0, 7701945264, 0, 0, 1918401380, 256054161,
    0, 0, 747322439, 0, 1380665558, 2184329064, 0, 3414380348, 0, 0, 3847361830, 9528998369, 1220140313, 1260940559, 3161296182,
    351995060, 1448687177, 0, 799078844, 5187821450, 5093324022, 1136706357, 5208712040, 0, 0, 0, 8784926057, 11048968147, 0, 6756344603,
    0, 0, 1757739792, 0, 0, 7639186143, 5000441211, 0, 0, 2077468958, 0, 3696252714, 7680221886, 7401727694, 16955125948,
    4880215929, 1680883864, 0, 0, 23384600, 13684227698, 15950019520, 0, 0, 2444325913, 2964433675, 0, 2205667403, 6040746635, 14754972208,
    4905281130, 0, 0, 0, 10649581911, 15904476584, 0, 16814354938, 0, 5327656485, 0, 0, 2391168611, 2237440526, 4276463740,
    0, 4133768891, 0, 0, 50170781, 0, 0, 0, 0, 0, 1749194993, 3532533741, 11844045666, 1570122551, 0,
    10094850674, 0, 1878422541, 1570122551, 3627617534, 1494198638, 0, 0, 0, 0, 0, 1899934427, 0, 1360380400, 0,
    868197537, 2853190491, 895857460, 3963540395, 3389047668, 0, 0, 0, 0, 0, 3592146290, 3680504543, 1973330446, 3800108094, 0,
    0, 0, 0, 2402575848, 0, 1740583505, 0, 3083255264, 0, 0, 0, 10371753868, 9248872748, 0, 0,
    0, 1850048834, 4530176934, 10309044417, 0, 6923331328, 0, 0, 0, 0, 0, 10237958339, 9692501991, 0, 0,
    906305092, 0, 4969342573, 13820577880, 4305651167, 0, 0, 2329459804, 0, 0, 1912258544, 0, 0, 0, 0,
    0, 3301080278, 4067858228, 9410985641, 264510680, 0, 0, 3635217577, 0, 5743159798, 6116676068, 0, 4173873831, 0, 0,
    0, 0, 0, 1948008929, 0, 0, 1948008929, 410742222, 1948008929, 0, 1948008929, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 8009285105, 19370918395, 15908512893, 0, 1901171254, 0, 21272089649,
    6296986134, 0, 0, 0, 0, 0, 0, 0, 18045172526, 12360061340, 1395325307, 0, 0, 12151184269, 8141216321,
    16880751406, 14097631627, 0, 2845546828, 0, 0, 3408033009, 0, 474242703, 893428435, 3105029638, 0, 0, 6725539073, 2642621463,
    309263835, 3953195389, 211604436, 0, 1019275528, 0, 0, 517278199, 0, 0, 0, 0, 0, 297432051, 0,
    0, 0, 0, 0, 2374014602, 10225429752, 0, 148359828, 0, 16003342307, 0, 16985874142, 10267271100, 7115898791, 0,
    0, 0, 0, 0, 133166404, 0, 0, 0, 52719642, 0, 4125518528, 25925922469, 4832237096, 10621891656, 0,
    12934904182, 0, 706718568, 14677762831, 4093901852, 1653640842, 0, 0, 0, 0, 291990075, 1464341270, 0, 0, 0,
    3624995235, 0, 14905215428, 6721228162, 4958115318, 0, 11792240893, 0, 6721228162, 523447104, 8167245658, 11280220193, 0, 0, 0,
    0, 221721089, 0, 0, 0, 0, 0, 0, 2917497618, 10551817594, 5020328029, 0, 8007711404, 0, 13469315212,
    6227349169, 5090213786, 0, 0, 0, 0, 0, 362063887, 0, 0, 0, 0, 0, 1436438663, 0,
    0, 0, 0, 0, 2312896391, 2890541840, 0, 5412836268, 0, 2185382719, 0, 0, 0, 0, 0,
    0, 5637752181, 0, 0, 2257332705, 66834802, 0, 1658234565, 2604976015, 2767738250, 0, 1542590589, 0, 1535746019, 503560975,
    1154673590, 6844570, 439220929, 209256492, 1225267763, 4176530128, 0, 0, 2639005530, 3727818455, 0, 0, 963952153, 2119219166, 0,
    90436367, 756392633, 1823266341, 0, 3221188115, 0, 0, 0, 1346077471, 5057996054, 2794392986, 4949278293, 0, 5388350638, 275252482,
    2958212849, 0, 0, 0, 1443618957, 0, 3166094453, 10666949129, 0, 2822688594, 0, 892461567, 0, 0, 0,
    1509984656, 0, 4376971128, 0, 3753181122, 0, 842748620, 2525652712, 3299692305, 3013901752, 1016519666, 0, 0, 822354630, 0,
    3542172378, 20393990, 195697183, 0, 1846356093, 1025700780, 0, 0, 513632603, 0, 304338759, 304338759, 0, 0, 0,
    0, 29263460, 29263460, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29263460, 29263460,
    0, 0, 0, 0, 124875721, 992964267, 0, 0, 226702640, 0, 0, 0, 0, 0, 0,
    0, 2442238423, 0, 0, 365112891, 572523780, 3481969142, 3066422054, 38283200, 5054460043, 3443685942, 0, 572523780, 2480521623, 0,
    0, 2396893723, 0, 0, 2336414184, 0, 1697040914, 0, 4573275729, 4411757808, 29472328, 1188408796, 0, 1877965711, 412987708,
    0, 1705046519, 0, 4989846989, 1966874601, 4403198745, 127289040, 890733852, 0, 0, 1591621057, 0, 877683772, 541430977, 0,
    0, 5996128411, 0, 7015871599, 9054846154, 0, 342687275, 4517619349, 1066280450, 2276716393, 0, 0, 934654731, 0, 0,
    0, 9217893594, 474246847, 0, 0, 0, 0, 4259314230, 1436056346, 4640697793, 0, 0, 0, 0, 560486079,
    296786283, 2298165992, 1436056346, 0, 1046391432, 0, 0, 0, 0, 1420790050, 248581002, 3666238431, 318117256, 11221363595, 0,
    5982915422, 4093859287, 0, 7064095443, 0, 0, 0, 2948921179, 4117125449, 215511089, 4216033144, 0, 0, 0, 0,
    1199751581, 0, 0, 1995047708, 331833003, 0, 0, 0, 7327192400, 0, 0, 10852245756, 18473821674, 1180913558, 0,
    0, 0, 0, 0, 857366393, 647841563, 0, 0, 199813114, 0, 123752665, 1144142989, 0, 0, 0,
    0, 636916724, 636916724, 0, 0, 0, 0, 15551136, 15551136, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 15551136, 15551136, 0, 0, 0, 0, 1484837899, 3202294780, 0, 0, 0,
    0, 348938666, 462994705, 0, 0, 4587912519, 0, 488097755, 0, 0, 0, 1592183717, 0, 334292776, 0,
    0, 0, 726012074, 0, 749616703, 0, 0, 0, 0, 0, 1080508095, 387182253, 0, 0, 889855141,
    0, 0, 1636739427, 0, 0, 396092388, 0, 1061257487, 1061257487, 0, 0, 0, 0, 215414105, 215414105,
    0, 0, 0, 0, 2835504, 2835504, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2835504, 2835504, 0, 0, 0, 0, 215414105, 215414105, 0, 0, 0, 0, 3703011654, 1565922171,
    0, 0, 1460682110, 0, 488879934, 488879934, 0, 0, 0, 0, 65811494, 65811494, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 65811494, 65811494, 0, 0, 0, 0, 488879934, 488879934,
    0, 0, 0, 0, 41458846, 41458846, 0, 0, 0, 0, 96956498, 96956498, 0, 0, 0,
    0, 18929846, 18929846, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18929846, 18929846,
    0, 0, 0, 0, 96956498, 96956498, 0, 0, 0, 0, 41458846, 41458846, 0, 0, 0,
    0, 40015017, 40015017, 0, 0, 0, 0, 8099453, 8099453, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 8099453, 8099453, 0, 0, 0, 0, 40015017, 40015017, 0, 0, 0,
    0, 84379602, 84379602, 0, 0, 0, 0, 150524856, 150524856, 0, 0, 0, 0, 86021045, 86021045,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 86021045, 86021045, 0, 0, 0,
    0, 150524856, 150524856, 0, 0, 0, 0, 84379602, 84379602, 0, 0, 0, 0, 36425024, 36425024,
    0, 0, 0, 0, 90708061, 90708061, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 90708061, 90708061, 0, 0, 0, 0, 36425024, 36425024, 0, 0, 0, 0, 32585302, 32585302,
    0, 0, 0, 0, 38418926, 38418926, 0, 0, 0, 0, 100988352, 100988352, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 100988352, 100988352, 0, 0, 0, 0, 38418926, 38418926,
    0, 0, 0, 0, 32585302, 32585302, 0, 0, 0, 0, 85388568, 85388568, 0, 0, 0,
    0, 32040682, 32040682, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32040682, 32040682,
    0, 0, 0, 0, 85388568, 85388568, 0, 0, 0, 0, 42059478, 42059478, 0, 0, 0,
    0, 51437159, 51437159, 0, 0, 0, 0, 125425889, 125425889, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 125425889, 125425889, 0, 0, 0, 0, 51437159, 51437159, 0, 0, 0,
    0, 42059478, 42059478, 0, 0, 0, 0, 151601246, 244079925, 0, 0, 0, 0, 742735150, 0,
    0, 0, 585616507, 0, 6514211492, 1488577752, 0, 14468520165, 0, 6833390205, 1744108167, 1480842938, 0, 2246848727, 0,
    0, 0, 2270508136, 2246848727, 3356540144, 70948726, 0, 6521430689, 0, 0, 0, 3102895245, 0, 5776212015, 2567689004,
    0, 0, 651187635, 6377029362, 71147591, 3718017691, 0, 0, 0, 1823649832, 1551375264, 775723505, 0, 1810417963, 1665555242,
    0, 3434556329, 1573552028, 2203647260, 393229296, 4619939091, 0, 4619939091, 0, 3827785625, 0, 597276112, 0, 4215766538, 5504941536,
    2723061180, 1019854221, 0, 5999643599, 0, 0, 0, 0, 0, 2803731281, 2723061180, 1926614438, 0, 0, 1727616033,
    0, 0, 6551004679, 4490092064, 0, 0, 0, 1341021102, 0, 0, 573329590, 0, 0, 215351862, 0,
    0, 0, 1056135546, 0, 0, 0, 0, 0, 0, 0, 5045492526, 0, 3187205470, 812432516, 3051576512,
    114054898, 2133999312, 210076153, 105882214, 438730731, 0, 256892541, 0, 0, 0, 7220036694, 0, 0, 1803064104, 550240573,
    7363582392, 2819665841, 2057717135, 618403009, 0, 0, 5840718686, 0, 0, 0, 0, 0, 4087268028, 0, 2397489421,
    2811402319, 693287977, 1120007939, 2564381434, 0, 0, 0, 0, 0, 0, 9457305676, 0, 0, 2507934800, 5125031924,
    0, 0, 741354022, 1216146078, 0, 0, 3237511009, 3867761210, 0, 0, 468298078, 2969393006, 0, 0, 1602522570,
    0, 9025561028, 411341422, 1985673411, 2270777525, 2195170240, 0, 0, 2410039159, 1146999224, 0, 3157404028, 1770804492, 2016417141, 0,
    0, 0, 0, 1395265839, 426816133, 2269396882, 0, 2270862585, 919457984, 6951390738, 606905144, 0, 3437192233, 1893289333, 0,
    0, 3484041431, 175172504, 1564565705, 631579248, 0, 0, 170976196, 2112341274, 2091654091, 0, 549138877, 416242008, 0, 0,
    0, 1831102060, 0, 0, 0, 0, 0, 322641954, 970407148, 0, 0, 0, 0, 197330322, 860643417,
    0, 0, 0, 0, 210531554, 953227394, 0, 0, 83655028, 0, 47927105, 1635965393, 0, 0, 1801263061,
    0, 8035727, 8035727, 0, 0, 0, 0, 367781219, 367781219, 0, 0, 0, 0, 526563128, 526563128,
    0, 0, 0, 0, 57958829, 57958829, 0, 0, 0, 0, 563687726, 563687726, 0, 0, 0,
    0, 1662033583, 18571730, 0, 0, 448577398, 0, 304044205, 36701494, 0, 0, 0, 0, 1336661155, 4319040626,
    0, 0, 0, 0, 51431980, 51431980, 0, 0, 0, 0, 167418017, 534658439, 0, 0, 0,
    0, 0, 0, 0, 6840406554, 3444971689, 1116253232, 9319104537, 2992389982, 0, 5142776088, 0, 1904194587, 0, 3247783409,
    0, 0, 0, 0, 0, 7300269218, 0, 3406022600, 7286014667, 0, 7216741659, 0, 105857447, 0, 5308721199,
    0, 2433290844, 478204618, 0, 475058924, 2238423329, 0, 0, 3629002290, 0, 3870119693, 0, 3294400699, 1860738634, 3079868908,
    0, 5893940391, 0, 0, 9508342892, 4843887274, 2024137106, 0, 4810121150, 0, 4810121150, 3869803285, 0, 0, 5918193759,
    0, 0, 5298862518, 0, 2703743617, 0, 0, 0, 2200621661, 0, 2859925499, 0, 4760911399, 2057167782, 1682675434,
    0, 3601094419, 1766229163, 864419245, 0, 0, 2736675174, 0, 10447103348, 0, 11311522592, 0, 3637121134, 0, 543341261,
    0, 205316597, 0, 0, 0, 1132641942, 0, 1243958702, 0, 0, 0, 1717040908, 0, 323763481, 0,
    5319922545, 3388426756, 9021414354, 705877832, 1003498665, 1080685738, 2504723353, 0, 0, 9021414354, 1029641313, 0, 0, 923938145, 0,
    0, 0, 1733421823, 1156313411, 2252688842, 5408018476, 3956071715, 486451430, 0, 1960182143, 0, 0, 0, 0, 0,
    379259548, 1393554851, 366866038, 11649958488, 2989180077, 381177341, 0, 0, 0, 111831437, 8224509698, 0, 0, 6619129655, 0,
    0, 6961068297, 7460266036, 2537193224, 0, 5089959947, 9224286796, 0, 0, 197987960, 4082505463, 0, 0, 140392513, 0,
    0, 0, 0, 0, 19858148427, 4539003243, 2925306382, 9485912120, 2925306382, 0, 0, 0, 12531601782, 0, 105151352,
    0, 2663918648, 0, 0, 3842413926, 894289123, 2293279585, 231272781, 1023088267, 0, 0, 0, 683243587, 1568161041, 0,
    3519304993, 5225515658, 0, 0, 4153753823, 552524856, 2529099110, 821783754, 6760183958, 0, 0, 4847088654, 0, 142477147, 939243557,
    2759003273, 3344531675, 0, 0, 362207557, 362207557, 0, 0, 0, 0, 1222167157, 334154479, 0, 0, 480583038,
    0, 79019085, 178040948, 0, 0, 12352603, 0, 394732464, 875704194, 0, 0, 0, 0, 37819793, 0,
    0, 0, 269663978, 0, 436162065, 434044558, 0, 0, 936960527, 0, 38556978, 38556978, 0, 0, 0,
    0, 69349752, 69349752, 0, 0, 0, 0, 39276081, 39276081, 0, 0, 0, 0, 16061882, 16061882,
    0, 0, 0, 0, 7852666, 7852666, 0, 0, 0, 0, 774861720, 0, 0, 0, 0,
    0, 116210579, 462835224, 0, 0, 565181005, 0, 0, 213322185, 0, 0, 338135153, 0, 11213589, 11213589,
    0, 0, 0, 331646217, 136208196, 64326677, 0, 0, 0, 0, 0, 7776228635, 0, 12909542063, 18619370895,
    1996719231, 1331546495, 3156408594, 6125664325, 29878348649, 0, 13428391751, 0, 0, 0, 0, 0, 0, 770208120, 7002848090,
    0, 2207145887, 2248116162, 0, 7644815023, 73848164, 770208120, 0, 5349182188, 0, 0, 0, 0, 6160131606, 0,
    10555734214, 5570134528, 9219491677, 0, 2467780988, 0, 5326688690, 0, 5403379556, 0, 0, 0, 0, 0, 1623795613,
    2284096523, 5007616652, 3317044239, 0, 6040564369, 0, 5967646146, 0, 2233453423, 0, 1056933948, 0, 2479801863, 0, 2588214003,
    0, 0, 0, 2683002761, 0, 8957150210, 0, 8802902480, 1076778872, 0, 0, 0, 7350926322, 11997871651, 0,
    0, 13256598558, 0, 0, 3463956990, 1244056325, 0, 0, 3201175348, 1921437854, 0, 4105245849, 6914520876, 1885345184, 0,
    0, 3242244462, 0, 0, 702573532, 0, 1535864682, 3739311499, 2858742889, 3795567990, 0, 0, 0, 3592814894, 0,
    0, 0, 0, 5482429980, 0, 23776093002, 493489689, 0, 15385079963, 14430611612, 0, 2457329082, 8796213887, 5017068539, 0,
    0, 1664654370, 0, 0, 0, 2658017553, 0, 7534978440, 1956722096, 11082134902, 8913511733, 177995602, 0, 6771626211, 954087810,
    14484273650, 0, 0, 10306042694, 7534978440, 0, 0, 966537124, 9525222960, 7744799161, 4396978274, 0, 0, 0, 4417037129,
    3890486792, 0, 0, 911037011, 7821952944, 0, 0, 1361531130, 0, 3051433782, 162184565, 2391821047, 0, 4796938324, 1949569151,
    3062350068, 0, 0, 15191361830, 1711848574, 0, 0, 136116832, 136116832, 0, 0, 0, 0, 558973473, 558973473,
    0, 0, 0, 0, 336700131, 996380758, 0, 0, 0, 0, 488520278, 0, 0, 0, 427610709,
    0, 1940201675, 36735684, 0, 0, 0, 0, 380209975, 22330243, 0, 0, 326621471, 0, 175765136, 630753541,
    0, 0, 495586966, 0, 25004178, 25004178, 0, 0, 0, 0, 42862903, 42862903, 0, 0, 0,
    0, 75294953, 75294953, 0, 0, 0, 0, 34083101, 34083101, 0, 0, 0, 0, 7962429, 7962429,
    0, 0, 0, 0, 1016834246, 592818988, 0, 0, 1922914250, 0, 339558044, 852740627, 0, 0, 902506642,
    0, 1643856553, 0, 0, 0, 0, 0, 56624960, 56624960, 0, 0, 0, 1944487828, 1944487828, 0,
    0, 0, 0, 0, 0, 6828140570, 0, 0, 0, 0, 0, 1561955826, 0, 0, 0,
    0, 2250853637, 1561955826, 0, 1181943868, 0, 929673979, 0, 0, 0, 0, 487699670, 0, 0, 362523816,
    5345961575, 2456595405, 1886886608, 911094434, 3473246284, 2722938778, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 820660537, 0, 492565919, 0, 624507832, 0, 43134795, 0, 0, 0, 1053713424, 0, 173372228,
    0, 0, 4741435935, 0, 0, 3209875664, 0, 7981691104, 0, 101834168, 6467814430, 1186934683, 0, 530610326, 0,
    0, 0, 952564410, 0, 347700026, 0, 0, 0, 4526360147, 4526360147, 1073527927, 0, 0, 0, 0,
    1262337102, 0, 0, 204731167, 0, 0, 0, 0, 738577152, 0, 156110124, 482756154, 5464164820, 614628542, 2848368962,
    2151559133, 3661324824, 808422387, 0, 0, 0, 0, 0, 917500656, 0, 1919648804, 0, 0, 0, 0,
    3644514625, 3068520215, 1156429100, 3320914241, 0, 0, 785004930, 2140457575, 921000351, 235428749, 1180456666, 0, 0, 0, 0,
    3550634969, 0, 393279966, 6491074972, 4101148309, 14395177295, 1131670892, 0, 0, 0, 0, 0, 0, 0, 31517399,
    0, 881657386, 0, 0, 0, 3439695792, 1585580787, 0, 3844610876, 2288663056, 8014925411, 3111675707, 1772256231, 17832738505, 4965790713,
    2318515956, 0, 0, 0, 0, 2131411217, 872258523, 1218057485, 0, 6722627548, 518096453, 5679783510, 0, 2831372249, 5913122804,
    0, 0, 0, 0, 0, 0, 0, 677343799, 1125254211, 0, 3548409116, 4311682649, 9247330741, 0, 0,
    14347022949, 789642218, 5698921625, 9843294840, 0, 4311682649, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 5171201104, 1573096099, 1472712850, 0, 4845995225, 0, 0, 1232844668, 4845995225, 483058031, 1573096099, 0, 0,
    0, 0, 680183067, 0, 0, 65210032, 0, 0, 3680902778, 0, 0, 2307415225, 435309396, 405245387, 1635568013,
    2303087520, 435309396, 382610050, 671847212, 0, 0, 0, 0, 1860971679, 0, 0, 5329378379, 0, 0, 0,
    0, 0, 0, 1965839531, 2163803086, 0, 2077079847, 1965839531, 0, 2472278903, 0, 0, 13344055403, 0, 0,
    0, 8770267396, 0, 0, 0, 1075337938, 1456716585, 0, 2075639232, 909277250, 0, 0, 0, 4441633067, 0,
    0, 0, 0, 0, 0, 5328236239, 0, 0, 0, 1399514552, 1399514552, 617821430, 4550034512, 4550034512, 0,
    0, 3537411918, 0, 0, 0, 0, 0, 0, 650963788, 0, 0, 0, 0, 1266093985, 0,
    0, 952162189, 0, 3260111425, 6930462708, 1714267827, 0, 1848355411, 179292274, 0, 0, 244094794, 0, 500734126, 0,
    0, 0, 1951178382, 3950152708, 4605433892, 0, 0, 3171419241, 4308559823, 0, 4154020585, 0, 0, 0, 3993624019,
    0, 0, 2522108842, 1958525884, 3261151450, 1644552909, 7186234816, 0, 6889314881, 13167147, 9958357, 0, 0, 1106537594, 0,
    0, 0, 6766860656, 6766860656, 4994332597, 0, 6148998530, 0, 0, 0, 0, 0, 0, 0, 0,
    163153891, 1628906980, 1409293364, 0, 4191308408, 2203027276, 3097422904, 1611559154, 853463835, 4896298109, 2443455077, 5079332983, 0, 0, 0,
    0, 0, 1022146991, 0, 0, 1268354065, 0, 0, 1233335306, 0, 2042948334, 1351171864, 764963990, 734552068, 79524000,
    3156551360, 111134901, 0, 0, 0, 0, 0, 0, 1583477789, 8468319301, 4906332202, 0, 5746824543, 0, 2876886737,
    2728069438, 0, 922768203, 0, 1875763238, 0, 0, 29138744, 713934415, 3734967672, 2598527850, 0, 11671759958, 2753016999, 2991894513,
    3389526094, 1598350154, 0, 0, 0, 0, 0, 0, 765476999, 5266063782, 0, 0, 3536357288, 903684961, 612554673,
    0, 1399991145, 793336945, 0, 3510777046, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1207851731,
    13171373616, 5408245716, 0, 8187378863, 2160597061, 528494366, 6330546558, 0, 1562378516, 0, 0, 2965398536, 0, 0, 0,
    179681696, 4801291734, 0, 20260785296, 0, 5748963300, 13318051450, 446973217, 1539068352, 0, 1637633012, 0, 0, 0, 0,
    0, 0, 0, 1143286560, 9459737417, 1432991032, 643406287, 5696166110, 0, 1277330957, 0, 0, 812404936, 0, 0,
    0, 72472037, 1956861401, 1578041034, 1578062144, 2359653406, 1925316462, 65907914, 1375916187, 0, 0, 855459762, 0, 0, 1257779599,
    0, 0, 0, 0, 0, 7375981954, 0, 2697129849, 4436954618, 1594964842, 6036663373, 0, 9211173126, 0, 1453773648,
    0, 0, 0, 0, 0, 0, 4062171017, 2403317065, 0, 3970199082, 0, 0, 2158501040, 0, 95839343,
    0, 1595781925, 0, 0, 0, 0, 0, 0, 2715927740, 7038475496, 18318274303, 0, 2760622172, 15954921485, 0,
    715415498, 0, 0, 0, 0, 5157210378, 3579066511, 3910564711, 0, 10740886826, 2263292489, 3397395584, 1373888954, 3509938156, 10740886826,
    0, 1647272223, 0, 0, 0, 1470355737, 0, 0, 0, 0, 0, 0, 10709576713, 5090216861, 0,
    5405408037, 0, 4439728885, 11365496680, 0, 0, 0, 0, 0, 0, 0, 6068736442, 0, 0, 0,
    3061946076, 6211902391, 4382076739, 5511676465, 0, 9325528773, 0, 925575319, 0, 0, 0, 3959757618, 5783093491, 336090901, 0,
    2069325716, 497017214, 0, 5308202295, 0, 0, 1890431902, 0, 0, 0, 0, 944430459, 0, 1253823124, 510601978,
    0, 0, 0, 1747722207, 0, 3615230297, 3070433896, 9977658042, 564949272, 0, 12755185592, 0, 0, 0, 7626193732,
    0, 0, 222553833, 2368591179, 3228690065, 0, 475451835, 0, 0, 2170909825, 0, 4855758764, 0, 1895268300, 0,
    1197968005, 0, 5533711862, 0, 2085299132, 1219496074, 16942583806, 8483175078, 0, 3450495573, 5604127446, 4928399964, 0, 0, 0,
    0, 0, 1689611068, 0, 1821852765, 0, 0, 0, 323384682, 840783261, 3830538470, 1773318833, 11121419386, 0, 2261653119,
    4532477272, 1722653209, 1053538929, 0, 0, 0, 0, 0, 0, 0, 1166353655, 0, 6664686608, 3655036477, 0,
    7767400876, 4535533121, 10029265973, 1304180606, 9424363, 0, 0, 0, 0, 4859307781, 0, 699928315, 3067487950, 3508912660, 2542416369,
    6202717332, 3067487950, 4397067808, 3016819727, 0, 0, 0, 0, 2198646034, 0, 6620262065, 68195014, 0, 0, 0,
    221296042, 765923334, 0, 1433146511, 5075387581, 2541612949, 254492202, 425166392, 590932919, 0, 0, 0, 0, 0, 1036619663,
    2456225899, 924860220, 695473633, 1753362437, 0, 4061491488, 2732298424, 0, 4464992358, 0, 1569271362, 0, 0, 0, 2544654773,
    0, 0, 0, 3426634851, 1637544885, 0, 5035014554, 1841611190, 0, 1585023661, 0, 0, 0, 0, 3697154660,
    0, 1637824650, 5412479514, 0, 357023610, 1402685172, 0, 0, 482425938, 4389744117, 121853159, 0, 3839505261, 4458421808, 0,
    482425938, 357023610, 68677691, 0, 0, 820200061, 0, 594305529, 594305529, 0, 0, 495747387, 4315748634, 4315748634, 0,
    0, 0, 7873086282, 0, 0, 0, 0, 0, 3742880253, 0, 1116382237, 419828076, 0, 1117165249, 0,
    8011983131, 0, 0, 5394554379, 2666860211, 5210403434, 0, 410971821, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 7691792475, 4234021946, 0, 17574323401, 10259424579, 8445276444, 8684579600, 0, 13210848014, 0, 0, 3039734071,
    0, 0, 3227356928, 1693645922, 742302112, 0, 0, 496413041, 3664075007, 2746869907, 0, 7709482682, 0, 4335794118, 0,
    0, 0, 8009502538, 73136096, 212963803, 0, 315088167, 529047763, 2255872140, 3173450714, 315088167, 0, 2717539047, 0, 0,
    0, 0, 2561359427, 0, 10795390086, 0, 5092932172, 0, 0, 5531083885, 0, 2432903688, 0, 1164044466, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 2333901189, 1504583428, 11962003997, 651187711, 0, 7680316945, 3919560325,
    77373966, 11829981728, 544455888, 0, 0, 0, 0, 0, 4339327808, 0, 5635100583, 0, 3646901279, 7921687274, 0,
    2455234007, 5477158158, 1036989876, 0, 633458459, 0, 0, 0, 0, 4156487463, 733583071, 0, 4193335914, 0, 568461917,
    6428749359, 2121222026, 5916115992, 3643854097, 0, 0, 0, 0, 0, 0, 0, 1008503428, 6818931264, 2471645571, 5576056892,
    652209563, 1463457000, 0, 0, 282754148, 0, 0, 0, 1193866319, 0, 363721996, 0, 0, 0, 0,
    0, 0, 4143869385, 0, 18144359984, 9521963131, 0, 22392897584, 7539168461, 0, 0, 11117017857, 0, 0, 1996171396,
    409482283, 2032891631, 657865694, 4530970207, 849542381, 3305573883, 0, 0, 0, 0, 2721217104, 0, 0, 0, 4848907519,
    4432713519, 0, 0, 0, 9928239674, 4432713519, 6331676210, 15806319664, 4848907519, 3488407621, 0, 0, 0, 0, 938379727,
    0, 0, 4469399741, 3182506920, 372599735, 6685567976, 3214126057, 495039646, 3182506920, 0, 0, 0, 0, 0, 2109783652,
    0, 1706541803, 0, 0, 0, 5293875724, 2181376508, 4921824846, 0, 6932708547, 0, 2569099281, 0, 3992608851, 7993917993,
    0, 0, 988584964, 0, 0, 8105529066, 0, 12367399379, 0, 524874788, 6328043362, 347103391, 3062490071, 11524888487, 0,
    0, 0, 0, 0, 0, 1465592982, 6616667264, 4013573961, 0, 1430194116, 4447185673, 5962145548, 6108878004, 0, 959236797,
    506356184, 0, 0, 0, 0, 2723613741, 0, 570010511, 0, 0, 0, 0, 3703173941, 12800099929, 0,
    845153982, 4318185632, 0, 0, 4491016078, 5507270737, 0, 0, 2685853152, 0, 0, 4642873659, 0, 6300814874, 0,
    8090303759, 0, 6205360193, 5620767955, 1778332645, 0, 0, 1849886458, 0, 0, 0, 7672212364, 13695553758, 2284864550, 0,
    2824773471, 1137091581, 6202126750, 2840061373, 0, 178785356, 2390580111, 0, 0, 0, 0, 3499060866, 0, 29004470, 5212890,
    0, 1880316895, 0, 8419101376, 3713665417, 0, 4741312143, 6714972024, 1967548875, 11327064997, 3584405553, 0, 0, 0, 0,
    0, 0, 8688676004, 5193176775, 0, 0, 4721859140, 0, 1470036556, 7194163160, 0, 0, 0, 1767037447, 0,
    0, 0, 8366458919, 4936566211, 1244102571, 0, 1629037851, 4264811033, 0, 0, 0, 3429892708, 0, 0, 0,
    0, 0, 861584018, 0, 2371282100, 0, 0, 0, 1347304058, 0, 740429498, 597718883, 2495756558, 1756810616, 1940164885,
    817907999, 2511519387, 1949442848, 0, 1138014964, 0, 0, 0, 5169456721, 3426247393, 0, 0, 0, 7623119191, 0,
    0, 0, 0, 4518064529, 0, 0, 0, 0, 2934376652, 0, 5019224195, 389833332, 0, 0, 7842525568,
    0, 0, 4031021164, 5722915930, 1132824280, 0, 2889167263, 5722915930, 0, 4031021164, 0, 0, 0, 0, 0,
    0, 45093509, 45093509, 0, 0, 2743731924, 4338905798, 4338905798, 0, 0, 409444099, 3819974388, 0, 0, 0,
    0, 0, 0, 0, 0, 4259365251, 0, 7107893752, 3551788694, 5469131381, 0, 1241885035, 7195911028, 591418791, 0,
    1769681944, 1558516972, 0, 0, 0, 365672609, 0, 966695744, 0, 0, 0, 6389015376, 7274146361, 0, 0,
    2208763419, 1831414398, 4467585132, 0, 0, 9760016030, 0, 0, 0, 0, 0, 2150370550, 0, 7633684564, 1369829638,
    18054989700, 0, 1022825033, 10218896059, 0, 0, 0, 1783674931, 0, 0, 0, 7207039138, 1049431426, 4094701746, 0,
    3217920851, 6594319760, 0, 6594319760, 3217920851, 0, 1049431426, 0, 0, 0, 0, 0, 570315409, 7511719548, 2692620113,
    4764529828, 1920693057, 2201693276, 8833879510, 0, 4571764271, 0, 240261456, 0, 0, 0, 2490674918, 0, 0, 160315662,
    0, 0, 0, 10150487154, 17886112283, 4160966866, 11036683805, 25606101903, 0, 10687772237, 22041803299, 0, 0, 0, 0,
    0, 0, 2031197726, 0, 2004135304, 5440296692, 3138998433, 12491821851, 0, 5169135019, 5399587092, 342633648, 0, 0, 0,
    0, 0, 0, 6637878766, 0, 0, 3317825942, 0, 0, 5574899716, 5912185120, 0, 2594359178, 0, 0,
    1223303195, 0, 2475721192, 0, 1171015201, 1611043237, 4066476005, 1171015201, 3712913932, 0, 1252417997, 2843172809, 0, 1611043237, 0,
    0, 0, 475760758, 0, 876655849, 99208280, 0, 0, 3951310332, 8106671840, 3379567176, 0, 1863377207, 2097509164, 0,
    6001238372, 0, 0, 0, 0, 2371195173, 0, 0, 0, 0, 16871446652, 3145587213, 12296111364, 3525950293, 3039656186,
    14809206510, 1029386391, 6864103935, 0, 0, 0, 0, 0, 0, 5207800553, 1292893450, 0, 7055185380, 9677020323, 0,
    11509382392, 9248243042, 1532559916, 1639374307, 0, 0, 0, 0, 969197018, 0, 171259939, 0, 0, 0, 1695106035,
    13290710517, 10515909480, 0, 0, 3347230306, 0, 0, 5021531689, 1633236905, 0, 0, 11576717116, 0, 0, 0,
    0, 4957818044, 4433110355, 0, 11722516982, 3195874417, 0, 5365456290, 2354914608, 0, 0, 0, 0, 1173339317, 0,
    0, 4439916821, 2283153347, 381392968, 653591519, 3022475985, 0, 4657767448, 2288166109, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 6487958389, 0, 0, 14750451829, 2831747555, 0, 12762663675,
    0, 0, 0, 0, 172073794, 1392047455, 0, 0, 0, 9127300614, 3883212227, 2519525144, 6928982592, 3209098613, 0,
    1806517681, 0, 0, 0, 0, 0, 0, 946704084, 1613050271, 1668784580, 0, 0, 3430689371, 2791546810, 2662122680,
    6109916404, 0, 2551921039, 0, 0, 9776099841, 0, 5381801370, 0, 0, 0, 0, 0, 0, 5457160623,
    3159086784, 6597974513, 6797621961, 5806584387, 0, 0, 1818625446, 0, 0, 0, 0, 2187568692, 0, 5756431, 0,
    0, 0, 0, 0, 1351227605, 922469459, 356545837, 0, 414878739, 3737108450, 870745243, 326328987, 356545837, 0, 514199407,
    0, 0, 653251320, 0, 0, 0, 0, 0, 0, 0, 5593793237, 5190661203, 4500629502, 5498509495, 1529281082,
    12453403659, 3888262002, 0, 2358980920, 0, 0, 0, 0, 0, 0, 5066975423, 5982239832, 8230192802, 0, 7626570575,
    2973888468, 1056120276, 6403669966, 0, 3127824562, 0, 0, 0, 128146988, 0, 0, 0, 0, 0, 0,
    1667181220, 285237552, 0, 0, 9886478022, 14486788569, 7727341590, 6296164889, 0, 0, 0, 1906312004, 0, 0, 665786902,
    659473331, 611894469, 3549226195, 1460214289, 4735260681, 1818840256, 186269352, 939208560, 4255468278, 0, 2867655199, 0, 0, 529414468, 0,
    0, 440753239, 2864728863, 1717202231, 2205591521, 5650825261, 0, 1270709228, 5650825261, 0, 0, 529414468, 0, 0, 3257216635,
    3365706376, 5345775537, 505312895, 7155391026, 0, 0, 11450540583, 0, 3810216879, 0, 417355382, 0, 0, 0, 323257287,
    0, 0, 116710818, 0, 0, 2397737632, 0, 1443493076, 0, 0, 2102471206, 3712015425, 0, 7261024863, 2194411533,
    0, 91940327, 6288155439, 0, 0, 7127025344, 0, 6583589207, 0, 0, 2493968992, 9778781627, 4345205255, 3209421000, 877060121,
    0, 0, 0, 0, 0, 8896865556, 8583684154, 7873315774, 0, 3941680467, 0, 0, 145009857, 3941680467, 0,
    5568608762, 0, 0, 0, 0, 430396455, 0, 442231281, 0, 0, 0, 0, 0, 3782196485, 86093786,
    6013007348, 0, 4121713779, 5164934665, 0, 3930757600, 0, 6667155435, 0, 0, 0, 10481324880, 5817438404, 729594511, 0,
    4913255280, 2651636065, 0, 1955486772, 4341277172, 2333179623, 5245460296, 0, 0, 0, 0, 808525210, 0, 1960128908, 935372680,
    0, 0, 2937566101, 9546336104, 0, 7370963, 7753196648, 0, 8328002009, 3970683487, 0, 10103540484, 0, 4046349545, 0,
    0, 0, 3192213647, 8467376975, 6832894813, 0, 813857846, 0, 0, 1158330921, 813857846, 3192213647, 0, 0, 0,
    0, 0, 588721783, 0, 0, 0, 0, 199466729, 0, 0, 0, 100953333, 3571310574, 683306819, 5911385550,
    833779670, 936424465, 2888691649, 0, 1439645915, 0, 0, 0, 0, 1637668585, 1373261691, 4211708278, 23325420833, 8591069680, 8252529792,
    9508628475, 0, 0, 4211708278, 0, 0, 0, 0, 2347305499, 0, 823756344, 0, 0, 0, 1722524305,
    1104690100, 0, 0, 16912410477, 8631130227, 437491406, 1624956893, 7407699774, 1055325612, 0, 0, 0, 0, 0, 0,
    0, 675278487, 675278487, 0, 0, 0, 4265831372, 7270092220, 0, 7270092220, 0, 0, 7270092220, 8317638399, 15500556132,
    0, 3004260848, 0, 0, 0, 4114320273, 0, 0, 3261180528, 1247090274, 6628394648, 10233760224, 10233760224, 751219212, 4584432739,
    0, 2509961316, 0, 0, 0, 2494983391, 0, 2931932860, 112563677, 0, 0, 0, 0, 369252036, 0,
    92851259, 713146442, 127291726, 2631885734, 1082398478, 8807533677, 0, 9767976315, 0, 0, 0, 0, 0, 0, 3867200225,
    626940574, 12703668500, 1500046910, 0, 5116696006, 1500046910, 0, 0, 0, 0, 0, 906033761, 0, 1673353043, 0,
    0, 0, 0, 0, 719837158, 2318545942, 2996105565, 1281405184, 2089619505, 0, 2871902909, 69939472, 0, 2256099696, 0,
    0, 0, 6133915979, 0, 1615833200, 0, 4209026731, 4105644169, 0, 4756967275, 1908411037, 0, 1939631042, 0, 0,
    0, 0, 4036076904, 0, 279344933, 0, 3609163373, 0, 0, 0, 2444652318, 0, 3849096803, 423730847, 3010593607,
    3037750455, 0, 3112545221, 0, 185262682, 0, 0, 0, 0, 4231057932, 1055449591, 0, 6242019463, 0, 0,
    2618024581, 6242019463, 0, 0, 0, 0, 0, 0, 2653130351, 0, 0, 0, 0, 0, 1828910597,
    1477273818, 2325035848, 0, 0, 2634125178, 9021825754, 9021825754, 2283691722, 3803703362, 0, 41344126, 0, 0, 3538444743, 7012880445,
    4989524831, 0, 0, 8199934159, 0, 1451080088, 6379741636, 0, 7012880445, 0, 0, 0, 0, 0, 1787514966,
    0, 1408260426, 0, 0, 1149824956, 5071642475, 4051719583, 0, 0, 7109762474, 0, 2901894628, 5755894135, 0, 5071642475,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 807819314, 0, 0, 0,
    0, 0, 3930769195, 3930769195, 346975031, 273920922, 273824517, 716676509, 0, 716676509, 273824517, 0, 4204690117, 0, 0,
    0, 0, 12791442, 0, 0, 0, 0, 0, 325175885, 1064040174, 0, 1576473065, 4096928482, 0, 7631494923,
    8593741619, 2703424447, 5499126599, 0, 1393504035, 0, 0, 0, 2276961475, 0, 0, 0, 0, 0, 3139640516,
    1854126622, 535177152, 910931355, 3669254020, 1081021915, 5495506378, 0, 4006674506, 6781020272, 0, 0, 0, 0, 0, 790498714,
    0, 0, 0, 0, 0, 0, 7754477718, 0, 826334667, 8318980242, 0, 7754477718, 11331265722, 7704119292, 0,
    1441195616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1869042347, 0, 626823178, 0,
    0, 0, 2485190809, 1775805886, 575023307, 68352478, 639544266, 453536752, 7602581382, 1162921675, 639544266, 0, 2553543287, 0, 0,
    0, 0, 753515184, 0, 0, 1991081670, 0, 0, 0, 5580554962, 0, 0, 8978667750, 1624373962, 5580554962,
    3156435616, 5197256624, 0, 2545598964, 0, 0, 0, 0, 830021242, 0, 656546531, 2064995954, 0, 0, 3410340242,
    8066229200, 305871544, 1242866326, 3934673557, 6443504237, 6279299367, 3307871798, 2157905639, 1623410409, 1253028241, 0, 0, 0, 0, 1003057231,
    0, 0, 0, 0, 0, 2382428252, 0, 0, 2473678057, 0, 0, 1162676947, 5166577706, 0, 0,
    1589737438, 3011792443, 285240569, 3011792443, 2000048935, 215167902, 877436379, 0, 0, 0, 0, 364569980, 0, 1448764413, 0,
    0, 329099358, 0, 0, 0, 0, 4363685466, 3965280359, 0, 2943241666, 857586439, 0, 1695101639, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 485503477, 0, 566903669, 470095702, 0, 0, 0,
    0, 0, 68706655, 0, 1578845538, 86879022, 690403114, 1331727260, 0, 246707758, 0, 0, 0, 0, 13669978638,
    0, 8239236623, 8239236623, 2561395781, 0, 1551688159, 0, 0, 0, 0, 3819969, 0, 0, 0, 0,
    0, 906667417, 906667417, 0, 0, 0, 0, 161730416, 161730416, 0, 0, 0, 0, 22757047, 22757047,
    0, 0, 0, 0, 106424059, 106424059, 0, 0, 0, 0, 397852463, 397852463, 0, 0, 0,
    0, 1937912089, 1478400225, 0, 0, 0, 0, 585131100, 2866715849, 0, 0, 4354984835, 0, 3176803126, 0,
    0, 0, 3918828054, 0, 2598714435, 0, 0, 0, 5818979266, 5077641049, 278525080, 0, 0, 0, 0,
    0, 2843943741, 1493993957, 0, 0, 333494482, 0, 816726584, 653426797, 0, 0, 0, 0, 792942169, 792942169,
    0, 0, 0, 0, 194939928, 194939928, 0, 0, 0, 0, 58946582, 58946582, 0, 0, 0,
    0, 165922107, 165922107, 0, 0, 0, 0, 188135443, 188135443, 0, 0, 0, 0, 1142818904, 1142818904,
    0, 0, 0, 0, 0, 3491036640, 0, 0, 5239098334, 0, 92528497, 92528497, 0, 0, 0,
    0, 1097436581, 1767641332, 0, 0, 662809195, 0, 633414530, 122888678, 0, 0, 625904477, 0, 1242215629, 0,
    0, 0, 191801613, 0, 961311873, 961311873, 0, 0, 0, 0, 52694705, 52694705, 0, 0, 0,
    0, 89203245, 89203245, 0, 0, 0, 0, 48458924, 48458924, 0, 0, 0, 0, 60730506, 60730506,
    0, 0, 0, 0, 25140194, 25140194, 0, 0, 0, 0, 147766889, 147766889, 0, 0, 0,
    0, 49498816, 49498816, 0, 0, 0, 0, 316971961, 316971961, 0, 0, 0, 0, 1317558546, 1317558546,
    0, 0, 0, 0, 133272167, 133272167, 0, 0, 0, 0, 675568278, 675568278, 0, 0, 0,
    0, 22517398, 22517398, 0, 0, 0, 0, 157919850, 157919850, 0, 0, 0, 0, 86753115, 86753115,
    0, 0, 0, 0, 137399187, 137399187, 0, 0, 0, 0, 72955078, 72955078, 0, 0, 0,
    0, 54104006, 54104006, 0, 0, 0, 0, 1820616, 1820616, 0, 0, 0, 0, 109554459, 109554459,
    0, 0, 0, 0, 211904820, 211904820, 0, 0, 0, 0, 136157125, 136157125, 0, 0, 0,
    0, 205126669, 205126669, 0, 0, 0, 0, 177841652, 177841652, 0, 0, 0, 0, 75914929, 75914929,
    0, 0, 0, 0, 23442566, 23442566, 0, 0, 0, 0, 28153113, 28153113, 0, 0, 0,
    0, 34963178, 34963178, 0, 0, 0, 0, 43838967, 43838967, 0, 0, 0, 0, 28906022, 28906022,
    0, 0, 0, 0, 24015499, 24015499, 0, 0, 0, 0, 82332656, 82332656, 0, 0, 0,
    0, 75670805, 75670805, 0, 0, 0, 0, 77205576, 77205576, 0, 0, 0, 0, 72527615, 72527615,
    0, 0, 0, 0, 25050912, 25050912, 0, 0, 0, 0, 57340928, 57340928, 0, 0, 0,
    0, 149402906, 149402906, 0, 0, 0, 0, 40872715, 40872715, 0, 0, 0, 0, 198447493, 198447493,
    0, 0, 0, 0, 12478277, 12478277, 0, 0, 0, 0, 51305889, 51305889, 0, 0, 0,
    0, 27064524, 27064524, 0, 0, 0, 0, 26329429, 26329429, 0, 0, 0, 0, 104354443, 104354443,
    0, 0, 0, 0, 65528330, 65528330, 0, 0, 0, 0, 138044841, 138044841, 0, 0, 0,
    0, 97720821, 97720821, 0, 0, 0, 0, 13234091, 13234091, 0, 0, 0, 0, 40217143, 40217143,
    0, 0, 0, 0, 98301829, 98301829, 0, 0, 0, 0, 5167561, 5167561, 0, 0, 0,
    0, 114074265, 114074265, 0, 0, 0, 0, 71355431, 71355431, 0, 0, 0, 0, 109750263, 109750263,
    0, 0, 0, 0, 50141478, 50141478, 0, 0, 0, 0, 174286482, 174286482, 0, 0, 0,
    0, 128730804, 128730804, 0, 0, 0, 0, 153158581, 153158581, 0, 0, 0, 0, 210773899, 210773899,
    0, 0, 0, 0, 50661969, 50661969, 0, 0, 0, 0, 29729702, 29729702, 0, 0, 0,
    0, 41984585, 41984585, 0, 0, 0, 0, 99528447, 99528447, 0, 0, 0, 0, 45086496, 45086496,
    0, 0, 0, 0, 13996251, 13996251, 0, 0, 0, 0, 18884063, 18884063, 0, 0, 0,
    0, 71164408, 71164408, 0, 0, 0, 0, 502054824, 502054824, 0, 0, 0, 0, 735601122, 735601122,
    0, 0, 0, 0, 188913250, 188913250, 0, 0, 0, 0, 196747440, 196747440, 0, 0, 0,
    0, 996781, 996781, 0, 0, 0, 0, 54927686, 54927686, 0, 0, 0, 0, 2603409, 2603409,
    0, 0, 0, 0, 64051167, 64051167, 0, 0, 0, 0, 101972787, 101972787, 0, 0, 0,
    0, 28531149, 28531149, 0, 0, 0, 0, 101612285, 101612285, 0, 0, 0, 0, 658848464, 658848464,
    0, 0, 0, 0, 463594317, 2155059158, 0, 0, 0, 0, 0, 1034464879, 0, 0, 3976606827,
    0, 68393728, 0, 0, 0, 3012533409, 0, 421660412, 421660412, 0, 0, 0, 0, 150584286, 150584286,
    0, 0, 0, 0, 47543557, 47543557, 0, 0, 0, 0, 75675014, 75675014, 0, 0, 0,
    0, 68987654, 68987654, 0, 0, 0, 0, 10537669, 10537669, 0, 0, 0, 0, 66657477, 66657477,
    0, 0, 0, 0, 629554798, 629554798, 0, 0, 0, 0, 225979567, 607254079, 0, 0, 537844898,
    0, 2627936945, 5067349899, 0, 0, 0, 0, 526580225, 0, 0, 0, 0, 0, 980778971, 980778971,
    0, 0, 0, 0, 293312347, 293312347, 0, 0, 0, 0, 170316049, 170316049, 0, 0, 0,
    0, 75674314, 75674314, 0, 0, 0, 0, 84789498, 84789498, 0, 0, 0, 0, 583632558, 583632558,
    0, 0, 0, 0, 2113892886, 0, 0, 0, 0, 0, 0, 682452846, 0, 0, 619451407,
    0, 736885003, 1106441365, 0, 0, 0, 0, 921475898, 0, 0, 0, 38255585, 0, 521475908, 521475908,
    0, 0, 0, 0, 8035727, 8035727, 0, 0, 0, 0, 38556978, 38556978, 0, 0, 0,
    0, 25004178, 25004178, 0, 0, 0, 0, 4633612092, 1091418925, 0, 0, 9087971451, 0, 0, 2493978931,
    0, 0, 4992502852, 0, 3235701812, 0, 0, 0, 0, 0, 0, 865940114, 0, 0, 2622408303,
    279953465, 0, 740285304, 0, 0, 0, 0, 190653311, 652629858, 0, 0, 0, 0, 969739059, 338920135,
    0, 0, 665710355, 0, 809351020, 809351020, 0, 0, 0, 0, 30778534, 30778534, 0, 0, 0,
    0, 56621450, 56621450, 0, 0, 0, 0, 33626342, 33626342, 0, 0, 0, 0, 15806948, 15806948,
    0, 0, 0, 0, 1533467922, 10582378352, 0, 0, 0, 0, 49498816, 49498816, 0, 0, 0,
    0, 563687726, 563687726, 0, 0, 0, 0, 2593544108, 1907121662, 0, 0, 0, 0, 48596044, 1090987033,
    0, 0, 754091971, 0, 57359780, 1189845547, 0, 0, 0, 0, 629243836, 629243836, 0, 0, 0,
    0, 52383742, 52383742, 0, 0, 0, 0, 29837974, 29837974, 0, 0, 0, 0, 8083281, 8083281,
    0, 0, 0, 0, 173867, 173867, 0, 0, 0, 0, 50360954, 50360954, 0, 0, 0,
    0, 150584286, 150584286, 0, 0, 0, 0, 112371856, 112371856, 0, 0, 0, 0, 7852666, 7852666,
    0, 0, 0, 0, 1120792630, 1120792630, 0, 0, 0, 0, 518463675, 518463675, 0, 0, 0,
    0, 659159427, 659159427, 0, 0, 0, 0, 22828361, 22828361, 0, 0, 0, 0, 33479204, 33479204,
    0, 0, 0, 0, 24742761, 24742761, 0, 0, 0, 0, 10683639, 10683639, 0, 0, 0,
    0, 1779728, 1779728, 0, 0, 0, 0, 54927686, 54927686, 0, 0, 0, 0, 1820616, 1820616,
    0, 0, 0, 0, 6831508, 6831508, 0, 0, 0, 0, 7962429, 7962429, 0, 0, 0,
    0, 24963885, 24963885, 0, 0, 0, 0, 51431980, 51431980, 0, 0, 0, 0, 47876811, 47876811,
    0, 0, 0, 0, 43126290, 43126290, 0, 0, 0, 0, 38567787, 38567787, 0, 0, 0,
    0, 3581577, 3581577, 0, 0, 0, 0, 13704895, 13704895, 0, 0, 0, 0, 41984585, 41984585,
    0, 0, 0, 0, 28906022, 28906022, 0, 0, 0, 0, 24839179, 24839179, 0, 0, 0,
    0, 34574943, 34574943, 0, 0, 0, 0, 56624960, 56624960, 0, 0, 0, 0, 4214305, 4214305,
    0, 0, 0, 0, 11213589, 11213589, 0, 0, 0, 0, 90517121, 90517121, 0, 0, 0,
    0, 16965285, 16965285, 0, 0, 0, 0, 22687358, 22687358, 0, 0, 0, 0, 89540788, 89540788,
    0, 0, 0, 0, 5167561, 5167561, 0, 0, 0, 0, 12478277, 12478277, 0, 0, 0,
    0, 34517663, 34517663, 0, 0, 0, 0, 47670282, 47670282, 0, 0, 0, 0, 90517121, 90517121,
    0, 0, 0, 0, 11213589, 11213589, 0, 0, 0, 0, 4214305, 4214305, 0, 0, 0,
    0, 56624960, 56624960, 0, 0, 0, 0, 34574943, 34574943, 0, 0, 0, 0, 47670282, 47670282,
    0, 0, 0, 0, 34517663, 34517663, 0, 0, 0, 0, 12478277, 12478277, 0, 0, 0,
    0, 5167561, 5167561, 0, 0, 0, 0, 89540788, 89540788, 0, 0, 0, 0, 22687358, 22687358,
    0, 0, 0, 0, 16965285, 16965285, 0, 0, 0, 0, 47876811, 47876811, 0, 0, 0,
    0, 51431980, 51431980, 0, 0, 0, 0, 24963885, 24963885, 0, 0, 0, 0, 7962429, 7962429,
    0, 0, 0, 0, 6831508, 6831508, 0, 0, 0, 0, 24839179, 24839179, 0, 0, 0,
    0, 28906022, 28906022, 0, 0, 0, 0, 41984585, 41984585, 0, 0, 0, 0, 13704895, 13704895,
    0, 0, 0, 0, 3581577, 3581577, 0, 0, 0, 0, 38567787, 38567787, 0, 0, 0,
    0, 43126290, 43126290, 0, 0, 0, 0, 659159427, 659159427, 0, 0, 0, 0, 518463675, 518463675,
    0, 0, 0, 0, 1120792630, 1120792630, 0, 0, 0, 0, 7852666, 7852666, 0, 0, 0,
    0, 112371856, 112371856, 0, 0, 0, 0, 1820616, 1820616, 0, 0, 0, 0, 54927686, 54927686,
    0, 0, 0, 0, 1779728, 1779728, 0, 0, 0, 0, 10683639, 10683639, 0, 0, 0,
    0, 24742761, 24742761, 0, 0, 0, 0, 33479204, 33479204, 0, 0, 0, 0, 22828361, 22828361,
    0, 0, 0, 0, 0, 2897099703, 0, 0, 137306928, 0, 658721058, 0, 0, 0, 0,
    0, 0, 2070701978, 0, 0, 50402913402, 0, 563687726, 563687726, 0, 0, 0, 0, 49498816, 49498816,
    0, 0, 0, 0, 150584286, 150584286, 0, 0, 0, 0, 50360954, 50360954, 0, 0, 0,
    0, 173867, 173867, 0, 0, 0, 0, 8083281, 8083281, 0, 0, 0, 0, 29837974, 29837974,
    0, 0, 0, 0, 52383742, 52383742, 0, 0, 0, 0, 7092156708, 0, 0, 0, 0,
    0, 362745360, 2380773538, 0, 0, 0, 0, 48906051, 2846752438, 0, 0, 0, 0, 1451938199, 1451938199,
    0, 0, 0, 0, 15806948, 15806948, 0, 0, 0, 0, 33626342, 33626342, 0, 0, 0,
    0, 56621450, 56621450, 0, 0, 0, 0, 30778534, 30778534, 0, 0, 0, 0, 8586718577, 1345607667,
    0, 0, 0, 297773883, 0, 466383731, 0, 0, 0, 0, 218979039, 0, 0, 0, 625525755,
    0, 1120792630, 1120792630, 0, 0, 0, 0, 1120792630, 1120792630, 0, 0, 0, 0, 2486055929, 0,
    0, 0, 0, 0, 66103246, 1080424000, 0, 0, 204607357, 0, 239966927, 692785551, 0, 0, 0,
    0, 439487726, 618575929, 0, 0, 0, 0, 108099739, 353006963, 0, 0, 0, 0, 24963885, 24963885,
    0, 0, 0, 0, 432206377, 0, 0, 0, 1266700835, 0, 122303436, 0, 0, 0, 603177480,
    0, 855163030, 384831743, 0, 0, 64864582, 0, 619144410, 619144410, 0, 0, 0, 0, 376508078, 376508078,
    0, 0, 0, 0, 49498816, 49498816, 0, 0, 0, 0, 47876811, 47876811, 0, 0, 0,
    0, 94803757, 94803757, 0, 0, 0, 0, 627797360, 1436222004, 0, 0, 592161911, 0, 419095358, 0,
    0, 0, 0, 0, 74452001, 0, 0, 0, 493677443, 0, 24963885, 24963885, 0, 0, 0,
    0, 24963885, 24963885, 0, 0, 0, 0, 1120792630, 1120792630, 0, 0, 0, 0, 787038473, 0,
    0, 0, 0, 0, 127829251, 14987178, 0, 0, 0, 151107026, 1151765812, 172026227, 0, 0, 0,
    0, 0, 544567170, 0, 0, 172860165, 0, 1250008046, 453821269, 0, 0, 0, 0, 4214305, 4214305,
    0, 0, 0, 0, 291951177, 0, 0, 0, 1623610876, 0, 530036007, 1611279, 0, 0, 733139599,
    0, 91289790, 440258378, 0, 0, 1752227031, 0, 11451787, 11451787, 0, 0, 0, 0, 46846525, 46846525,
    0, 0, 0, 0, 112371856, 112371856, 0, 0, 0, 0, 90517121, 90517121, 0, 0, 0,
    0, 459046580, 566384712, 0, 0, 0, 0, 986868164, 329001547, 0, 0, 267084821, 269547545, 66747213, 0,
    0, 0, 0, 0, 4214305, 4214305, 0, 0, 0, 0, 4214305, 4214305, 0, 0, 0,
    0, 24963885, 24963885, 0, 0, 0, 0, 330461995, 0, 0, 0, 605421606, 0, 361374537, 0,
    0, 0, 611219218, 0, 398503024, 155780100, 0, 0, 0, 0, 729166544, 0, 0, 0, 0,
    0, 1106185132, 1475048342, 0, 0, 0, 0, 4214305, 4214305, 0, 0, 0, 0, 95374759, 0,
    0, 0, 1379947558, 0, 497141649, 270096886, 0, 0, 375936393, 0, 102255067, 0, 0, 0, 311765797,
    0, 80260015, 80260015, 0, 0, 0, 0, 1850081, 1850081, 0, 0, 0, 0, 6831508, 6831508,
    0, 0, 0, 0, 34574943, 34574943, 0, 0, 0, 0, 396376595, 652960953, 0, 0, 0,
    0, 1571930868, 1472788491, 0, 0, 0, 14167600443, 0, 3786054521, 0, 0, 0, 0, 3218427325, 0,
    0, 0, 0, 0, 629499220, 629499220, 0, 0, 0, 0, 15952118, 15952118, 0, 0, 0,
    0, 82745632, 82745632, 0, 0, 0, 0, 120706324, 120706324, 0, 0, 0, 0, 79494472, 79494472,
    0, 0, 0, 0, 59531433, 59531433, 0, 0, 0, 0, 452652181, 452652181, 0, 0, 0,
    0, 1373636325, 2857546307, 0, 0, 382223701, 19273592527, 1160782193, 358156594, 0, 0, 0, 0, 91701016, 682098296,
    0, 0, 0, 0, 509036568, 1874521726, 0, 0, 0, 0, 439381118, 439381118, 0, 0, 0,
    0, 72356839, 72356839, 0, 0, 0, 0, 29593516, 29593516, 0, 0, 0, 0, 136202192, 136202192,
    0, 0, 0, 0, 54092096, 54092096, 0, 0, 0, 0, 87891827, 87891827, 0, 0, 0,
    0, 170279492, 170279492, 0, 0, 0, 0, 737402631, 341954550, 0, 0, 0, 0, 395148863, 0,
    0, 0, 223578719, 0, 3426319278, 2755944908, 0, 0, 1133514898, 0, 1765111818, 584647807, 0, 0, 351570653,
    0, 390680712, 390680712, 0, 0, 0, 0, 109125439, 109125439, 0, 0, 0, 0, 82558986, 82558986,
    0, 0, 0, 0, 57424481, 57424481, 0, 0, 0, 0, 131789237, 131789237, 0, 0, 0,
    0, 49550586, 49550586, 0, 0, 0, 0, 127505892, 127505892, 0, 0, 0, 0, 64287207, 64287207,
    0, 0, 0, 0, 432013652, 432013652, 0, 0, 0, 0, 1035104852, 0, 0, 0, 0,
    0, 87201609, 87201609, 0, 0, 0, 0, 77943252, 77943252, 0, 0, 0, 0, 199607157, 199607157,
    0, 0, 0, 0, 46595544, 46595544, 0, 0, 0, 0, 95597170, 95597170, 0, 0, 0,
    0, 9512904, 9512904, 0, 0, 0, 0, 68356655, 68356655, 0, 0, 0, 0, 15731568, 15731568,
    0, 0, 0, 0, 111957069, 111957069, 0, 0, 0, 0, 63477294, 63477294, 0, 0, 0,
    0, 163030363, 163030363, 0, 0, 0, 0, 1446267744, 1446267744, 0, 0, 0, 0, 50491194, 50491194,
    0, 0, 0, 0, 40555314, 40555314, 0, 0, 0, 0, 30790838, 30790838, 0, 0, 0,
    0, 18755979, 18755979, 0, 0, 0, 0, 84241316, 84241316, 0, 0, 0, 0, 59003767, 59003767,
    0, 0, 0, 0, 238373500, 238373500, 0, 0, 0, 0, 11447563, 11447563, 0, 0, 0,
    0, 82439468, 82439468, 0, 0, 0, 0, 5812916, 5812916, 0, 0, 0, 0, 27002470, 27002470,
    0, 0, 0, 0, 15227398, 15227398, 0, 0, 0, 0, 38556978, 38556978, 0, 0, 0,
    0, 38556978, 38556978, 0, 0, 0, 0, 56621450, 56621450, 0, 0, 0, 0, 8083281, 8083281,
    0, 0, 0, 0, 10683639, 10683639, 0, 0, 0, 0, 13704895, 13704895, 0, 0, 0,
    0, 5167561, 5167561, 0, 0, 0, 0, 5167561, 5167561, 0, 0, 0, 0, 13704895, 13704895,
    0, 0, 0, 0, 10683639, 10683639, 0, 0, 0, 0, 8083281, 8083281, 0, 0, 0,
    0, 56621450, 56621450, 0, 0, 0, 0, 83531099, 83531099, 0, 0, 0, 0, 7515409, 7515409,
    0, 0, 0, 0, 27943031, 27943031, 0, 0, 0, 0, 48767819, 48767819, 0, 0, 0,
    0, 61278283, 61278283, 0, 0, 0, 0, 97406775, 97406775, 0, 0, 0, 0, 161310989, 161310989,
    0, 0, 0, 0, 88510075, 88510075, 0, 0, 0, 0, 44036460, 44036460, 0, 0, 0,
    0, 17150117, 17150117, 0, 0, 0, 0, 3009370, 3009370, 0, 0, 0, 0, 18075206, 18075206,
    0, 0, 0, 0, 49704045, 49704045, 0, 0, 0, 0, 115440816, 115440816, 0, 0, 0,
    0, 593936915, 593936915, 0, 0, 0, 0, 44572756, 44572756, 0, 0, 0, 0, 117045652, 117045652,
    0, 0, 0, 0, 148862, 148862, 0, 0, 0, 0, 80186960, 80186960, 0, 0, 0,
    0, 3901263, 3901263, 0, 0, 0, 0, 121618834, 121618834, 0, 0, 0, 0, 42028812, 42028812,
    0, 0, 0, 0, 165053151, 165053151, 0, 0, 0, 0, 652723672, 652723672, 0, 0, 0,
    0, 0, 0, 0, 0, 638455846, 0, 4009820399, 529620822, 0, 0, 0, 0, 901067026, 0,
    0, 0, 0, 0, 587784989, 587784989, 0, 0, 0, 0, 61551241, 61551241, 0, 0, 0,
    0, 10540988, 10540988, 0, 0, 0, 0, 67153670, 67153670, 0, 0, 0, 0, 15084980, 15084980,
    0, 0, 0, 0, 59540423, 59540423, 0, 0, 0, 0, 43279462, 43279462, 0, 0, 0,
    0, 910673202, 910673202, 0, 0, 0, 0, 1132445913, 0, 0, 0, 2996611737, 0, 800884610, 0,
    0, 0, 0, 0, 2168508666, 0, 0, 0, 0, 0, 518463675, 518463675, 0, 0, 0,
    0, 51431980, 51431980, 0, 0, 0, 0, 11213589, 11213589, 0, 0, 0, 0, 56624960, 56624960,
    0, 0, 0, 0, 7962429, 7962429, 0, 0, 0, 0, 7852666, 7852666, 0, 0, 0,
    0, 0, 3282689004, 0, 0, 1114610970, 0, 1581277658, 3600080322, 0, 0, 263013617, 0, 520676236, 1191922916,
    0, 0, 92272357, 0, 881981337, 2149358721, 0, 0, 304508900, 0, 2231775791, 1542302365, 0, 0, 1284027223,
    0, 659159427, 659159427, 0, 0, 0, 0, 47876811, 47876811, 0, 0, 0, 0, 90517121, 90517121,
    0, 0, 0, 0, 34574943, 34574943, 0, 0, 0, 0, 6831508, 6831508, 0, 0, 0,
    0, 112371856, 112371856, 0, 0, 0, 0, 49498816, 49498816, 0, 0, 0, 0, 1451938199, 1451938199,
    0, 0, 0, 0, 511983835, 564304896, 0, 0, 610172253, 0, 1005190053, 1085449614, 0, 0, 875323335,
    0, 171654587, 1452656329, 0, 0, 811024809, 0, 629243836, 629243836, 0, 0, 0, 0, 22828361, 22828361,
    0, 0, 0, 0, 43126290, 43126290, 0, 0, 0, 0, 16965285, 16965285, 0, 0, 0,
    0, 47670282, 47670282, 0, 0, 0, 0, 24839179, 24839179, 0, 0, 0, 0, 1820616, 1820616,
    0, 0, 0, 0, 150584286, 150584286, 0, 0, 0, 0, 15806948, 15806948, 0, 0, 0,
    0, 558973473, 558973473, 0, 0, 0, 0, 521475908, 521475908, 0, 0, 0, 0, 809351020, 809351020,
    0, 0, 0, 0, 52383742, 52383742, 0, 0, 0, 0, 33479204, 33479204, 0, 0, 0,
    0, 38567787, 38567787, 0, 0, 0, 0, 22687358, 22687358, 0, 0, 0, 0, 34517663, 34517663,
    0, 0, 0, 0, 28906022, 28906022, 0, 0, 0, 0, 54927686, 54927686, 0, 0, 0,
    0, 50360954, 50360954, 0, 0, 0, 0, 33626342, 33626342, 0, 0, 0, 0, 25004178, 25004178,
    0, 0, 0, 0, 8035727, 8035727, 0, 0, 0, 0, 30778534, 30778534, 0, 0, 0,
    0, 29837974, 29837974, 0, 0, 0, 0, 24742761, 24742761, 0, 0, 0, 0, 3581577, 3581577,
    0, 0, 0, 0, 89540788, 89540788, 0, 0, 0, 0, 12478277, 12478277, 0, 0, 0,
    0, 41984585, 41984585, 0, 0, 0, 0, 1779728, 1779728, 0, 0, 0, 0, 173867, 173867,
    0, 0, 0, 0, 56621450, 56621450, 0, 0, 0, 0, 38556978, 38556978, 0, 0, 0,
    0, 38556978, 38556978, 0, 0, 0, 0, 56621450, 56621450, 0, 0, 0, 0, 8083281, 8083281,
    0, 0, 0, 0, 10683639, 10683639, 0, 0, 0, 0, 13704895, 13704895, 0, 0, 0,
    0, 5167561, 5167561, 0, 0, 0, 0, 5167561, 5167561, 0, 0, 0, 0, 13704895, 13704895,
    0, 0, 0, 0, 10683639, 10683639, 0, 0, 0, 0, 8083281, 8083281, 0, 0, 0,
    0, 30778534, 30778534, 0, 0, 0, 0, 8035727, 8035727, 0, 0, 0, 0, 25004178, 25004178,
    0, 0, 0, 0, 33626342, 33626342, 0, 0, 0, 0, 173867, 173867, 0, 0, 0,
    0, 1779728, 1779728, 0, 0, 0, 0, 41984585, 41984585, 0, 0, 0, 0, 12478277, 12478277,
    0, 0, 0, 0, 89540788, 89540788, 0, 0, 0, 0, 3581577, 3581577, 0, 0, 0,
    0, 24742761, 24742761, 0, 0, 0, 0, 29837974, 29837974, 0, 0, 0, 0, 809351020, 809351020,
    0, 0, 0, 0, 521475908, 521475908, 0, 0, 0, 0, 558973473, 558973473, 0, 0, 0,
    0, 15806948, 15806948, 0, 0, 0, 0, 50360954, 50360954, 0, 0, 0, 0, 54927686, 54927686,
    0, 0, 0, 0, 28906022, 28906022, 0, 0, 0, 0, 34517663, 34517663, 0, 0, 0,
    0, 22687358, 22687358, 0, 0, 0, 0, 38567787, 38567787, 0, 0, 0, 0, 33479204, 33479204,
    0, 0, 0, 0, 52383742, 52383742, 0, 0, 0, 0, 67127858399, 0, 0, 0, 0,
    0, 1451938199, 1451938199, 0, 0, 0, 0, 150584286, 150584286, 0, 0, 0, 0, 1820616, 1820616,
    0, 0, 0, 0, 24839179, 24839179, 0, 0, 0, 0, 47670282, 47670282, 0, 0, 0,
    0, 16965285, 16965285, 0, 0, 0, 0, 43126290, 43126290, 0, 0, 0, 0, 22828361, 22828361,
    0, 0, 0, 0, 10414398358, 808401805, 0, 0, 0, 0, 485192970, 204806460, 0, 0, 0,
    0, 231519876, 0, 0, 0, 149269272, 0, 553777556, 0, 0, 0, 0, 0, 255076490, 0,
    0, 0, 551822498, 0, 263656728, 0, 0, 0, 0, 0, 627233023, 254833177, 0, 0, 907027714,
    0, 0, 0, 0, 0, 0, 0, 43184651, 874020432, 0, 0, 1759515339, 0, 60173856, 278638424,
    0, 0, 1322572868, 0, 1225790604, 0, 0, 0, 788781905, 0, 414734175, 0, 0, 0, 0,
    0, 324773620, 784312828, 0, 0, 0, 0, 313342132, 0, 0, 0, 644046978, 0, 287694754, 0,
    0, 0, 920535760, 753439849, 482308636, 0, 0, 0, 0, 0, 204268532, 116930894, 0, 0, 0,
    0, 15184522, 478002834, 0, 0, 0, 0, 1432470402, 517676792, 0, 0, 51164155, 0, 340144557, 109729945,
    0, 0, 505938177, 0, 370756268, 1887700688, 0, 0, 1175375801, 0, 104882925, 645711817, 0, 0, 0,
    0, 1309795375, 597098368, 0, 0, 684586501, 0, 3389040890, 0, 0, 0, 0, 0, 415489449, 173404387,
    0, 0, 34121884, 0, 721201647, 1258943066, 0, 0, 0, 0, 439685276, 360092154, 0, 0, 722709669,
    0, 1561765622, 2833392652, 0, 0, 0, 0, 1053860173, 0, 0, 0, 1275776275, 0, 411832338, 120272597,
    0, 0, 1056015272, 0, 190065152, 0, 0, 0, 3863122819, 0, 460271094, 652525699, 0, 0, 0,
    0, 2073057298, 2202002483, 0, 0, 0, 0, 1621147004, 0, 0, 0, 24547993, 0, 419496450, 723022837,
    0, 0, 0, 0, 759605518, 974773977, 0, 0, 0, 0, 876408374, 2897717478, 0, 0, 1444304860,
    0, 117490571, 528133511, 0, 0, 1447709501, 0, 108652765, 0, 0, 0, 581713711, 0, 134918722, 0,
    0, 0, 0, 0, 65495826, 257549016, 0, 0, 0, 0, 63683233, 0, 0, 0, 479953694,
    0, 1459440521, 0, 0, 0, 476764753, 31633324, 191795288, 0, 0, 0, 0, 0, 245723938, 0,
    0, 0, 131082542, 0, 1236343855, 1673558515, 0, 0, 0, 0, 1821443142, 267089352, 0, 0, 157576970,
    0, 561690202, 0, 0, 0, 389917865, 0, 430019674, 655967321, 0, 0, 1051264190, 0, 1956282714, 0,
    0, 0, 426065567, 0, 412450216, 0, 0, 0, 0, 0, 166597360, 136622370, 0, 0, 0,
    0, 39284524, 1136621997, 0, 0, 143020419, 0, 495029570, 0, 0, 0, 558884250, 0, 818002544, 549669558,
    0, 0, 522914815, 0, 545082712, 0, 0, 0, 491172619, 0, 841550215, 0, 0, 0, 170860414,
    0, 549392595, 1931134207, 0, 0, 0, 0, 152737077, 273535115, 0, 0, 308186559, 0, 657908620, 0,
    0, 0, 825369903, 487896725, 27843661, 0, 0, 0, 0, 0, 647173752, 517282412, 0, 0, 54896920,
    0, 77435420, 0, 0, 0, 2826353323, 0, 328085253, 0, 0, 0, 796687251, 0, 660627103, 0,
    0, 0, 485733045, 0, 265731471, 315425159, 0, 0, 0, 0, 1444583978, 1886413211, 0, 0, 0,
    0, 197890849, 512332956, 0, 0, 682535054, 0, 1443754904, 0, 0, 0, 2268033392, 59024076, 0, 881621665,
    0, 0, 0, 0, 859261318, 897254795, 0, 0, 0, 0, 1424674521, 0, 0, 0, 458951379,
    0, 362020650, 803411975, 0, 0, 1236005252, 0, 302670591, 111183892, 0, 0, 0, 0, 159692223, 0,
    0, 0, 859301892, 0, 1825727130, 40222312, 0, 0, 1552882646, 0, 1345611888, 667891462, 0, 0, 0,
    0, 0, 82906029, 0, 0, 293752975, 0, 176517920, 0, 0, 0, 1664248877, 0, 30439228, 814150100,
    0, 0, 0, 0, 1448817367, 2954532028, 0, 0, 0, 0, 439277533, 469421096, 0, 0, 0,
    0, 1303933827, 0, 0, 0, 0, 0, 990563033, 0, 0, 0, 0, 0, 0, 128515292,
    0, 0, 301058205, 0, 971876840, 578896188, 0, 0, 0, 0, 173955532, 1504323635, 0, 0, 432374171,
    0, 442417222, 0, 0, 0, 277890761, 0, 461243121, 0, 0, 0, 1323587854, 187242231, 818090476, 272527407,
    0, 0, 0, 0, 1072116367, 0, 0, 0, 58005413, 0, 760512426, 812463629, 0, 0, 0,
    0, 374713274, 567352695, 0, 0, 0, 0, 52419868, 262179464, 0, 0, 0, 0, 1500044879, 4238286219,
    0, 0, 0, 0, 207918492, 988007840, 0, 0, 775095863, 0, 1187753314, 0, 0, 0, 572413113,
    0, 1125052641, 62120023, 0, 0, 0, 0, 169090482, 910536494, 0, 0, 0, 0, 369703539, 0,
    0, 0, 248908055, 0, 842070023, 878321088, 0, 0, 366499129, 0, 396566328, 0, 0, 0, 0,
    0, 79889769, 1057937649, 0, 0, 149283487, 0, 1750407774, 3915455263, 0, 0, 0, 0, 452800425, 3338671742,
    0, 0, 0, 0, 495137766, 1114093497, 0, 0, 0, 0, 600244232, 1602122598, 0, 0, 0,
    0, 1301756250, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36465608, 574604896, 177116669,
    0, 0, 0, 0, 705107635, 0, 0, 0, 0, 0, 1464486959, 3788563894, 0, 0, 0,
    0, 704556700, 742636074, 0, 0, 0, 0, 268809397, 412248409, 0, 0, 0, 0, 3194058054, 516395161,
    0, 0, 0, 0, 703787921, 0, 0, 0, 0, 0, 765079645, 1662706421, 0, 0, 651576485,
    0, 154104468, 0, 0, 0, 2321556308, 77917818, 0, 1090883848, 0, 0, 0, 0, 95744865, 0,
    0, 0, 378079552, 0, 461676001, 3265571645, 0, 0, 0, 0, 463504014, 544307541, 0, 0, 0,
    0, 44947620, 0, 0, 0, 0, 0, 428674049, 0, 0, 0, 0, 0, 624951232, 2048502842,
    0, 0, 0, 0, 1433799341, 228483886, 0, 0, 181034182, 0, 92045475, 451248120, 0, 0, 0,
    153183007, 0, 659275013, 0, 0, 0, 0, 752787174, 362266531, 0, 0, 0, 0, 594525700, 265404376,
    0, 0, 985791491, 0, 295843939, 763618010, 0, 0, 219100213, 0, 18024074, 25525550, 0, 0, 0,
    0, 356167913, 234339543, 0, 0, 433208980, 0, 1385713361, 832820059, 0, 0, 512601683, 0, 1780793335, 2705910695,
    0, 0, 0, 0, 130799770, 1074751974, 0, 0, 0, 751516469, 355531788, 0, 0, 0, 0,
    0, 1084755139, 1365943122, 0, 0, 0, 0, 970916457, 2069426303, 0, 0, 0, 0, 1555532174, 882852337,
    0, 0, 222254698, 232468683, 255274254, 102441, 0, 0, 0, 0, 0, 208285180, 0, 0, 351207940,
    0, 1287306536, 3641187174, 0, 0, 0, 0, 1396649747, 4247183965, 0, 0, 0, 0, 170672131, 962604873,
    0, 0, 1588743175, 0, 2014131008, 775220161, 0, 0, 2442752414, 0, 176367488, 740660482, 0, 0, 0,
    0, 1463044806, 2130728393, 0, 0, 0, 0, 1208467211, 227400668, 0, 0, 0, 188005688, 1383176345, 359133848,
    0, 0, 0, 0, 1011907106, 1074729289, 0, 0, 0, 0, 1369086472, 1665198058, 0, 0, 0,
    0, 1486871388, 92975980, 0, 0, 1209308756, 0, 851887867, 0, 0, 0, 696335261, 0, 4608241331, 0,
    0, 0, 0, 313941916, 0, 756933119, 0, 0, 0, 0, 893510082, 1687892320, 0, 0, 0,
    0, 457451064, 768302448, 0, 0, 0, 0, 181392701, 640482878, 0, 0, 0, 0, 73953431, 1182506339,
    0, 0, 189355528, 0, 283891653, 2056800527, 0, 0, 906623831, 0, 1733460438, 0, 0, 0, 0,
    0, 575471364, 1032175645, 0, 0, 174999370, 0, 0, 0, 0, 0, 225374223, 0, 373673219, 228644026,
    0, 0, 0, 0, 1040055586, 216354151, 0, 0, 448142427, 0, 287180782, 659703492, 0, 0, 0,
    0, 82192965, 134968738, 0, 0, 0, 0, 191905508, 1636121673, 0, 0, 725037138, 0, 0, 380291569,
    0, 0, 251044714, 0, 515157134, 0, 0, 0, 0, 0, 673037687, 0, 0, 0, 49872787,
    0, 610147252, 0, 0, 0, 0, 0, 192638909, 80247566, 0, 0, 1252109916, 131610785, 653118179, 305450892,
    0, 0, 0, 0, 706512212, 0, 0, 0, 280716491, 0, 301847649, 0, 0, 0, 240782577,
    0, 179208592, 596866885, 0, 0, 0, 0, 482366510, 28869658, 0, 0, 0, 0, 1592825876, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 764309750, 0, 335389307, 0, 0, 0, 390145952,
    0, 195954878, 252246979, 0, 0, 0, 0, 227723041, 0, 0, 0, 1353391995, 0, 530533717, 0,
    0, 0, 1667320729, 0, 592832278, 101654043, 0, 0, 994707749, 0, 830394866, 458198576, 0, 0, 0,
    0, 1749465196, 0, 0, 0, 3038950303, 0, 53061581, 1301960554, 0, 0, 0, 0, 282263376, 1771663127,
    0, 0, 1404813794, 23239923, 367937785, 538872178, 0, 0, 0, 0, 986745938, 0, 0, 0, 3606168,
    0, 770469043, 919920158, 0, 0, 1440101406, 0, 222888926, 692971796, 0, 0, 0, 0, 91979258, 0,
    0, 0, 1833922391, 0, 703892353, 379723013, 0, 0, 1260256343, 0, 0, 0, 0, 0, 462777913,
    0, 0, 243065053, 0, 0, 1599113685, 0, 379617674, 602338107, 0, 0, 0, 0, 8965095, 1062242967,
    0, 0, 2934910812, 0, 880431741, 0, 0, 0, 1223751088, 461466836, 69108129, 0, 0, 0, 0,
    0, 839058695, 0, 0, 0, 684700444, 0, 144764001, 4217260124, 0, 0, 0, 0, 0, 0,
    0, 0, 1668481846, 0, 365271512, 148882376, 0, 0, 3592575257, 475259781, 13711397, 0, 0, 0, 0,
    0, 1189746208, 1487459681, 0, 0, 218721778, 0, 491077067, 1238962982, 0, 0, 0, 0, 204628534, 266388545,
    0, 0, 0, 431688913, 0, 399385220, 0, 0, 0, 0, 262124154, 336103894, 0, 0, 701038685,
    149654410, 40343102, 0, 0, 0, 0, 0, 516136062, 0, 0, 0, 332841484, 401064893, 131774909, 123569946,
    0, 0, 0, 0, 504290910, 0, 0, 0, 1481958839, 1209397849, 480925728, 0, 0, 0, 0,
    0, 463095285, 0, 0, 0, 1884527005, 0, 0, 0, 0, 0, 0, 3919523226, 0, 0,
    0, 0, 0, 103341441, 0, 802241389, 0, 0, 0, 977319584, 0, 0, 0, 0, 0,
    1397135308, 0, 0, 0, 0, 0, 434701936, 0, 234100685, 0, 0, 0, 394256358, 0, 518225233,
    0, 0, 0, 164844320, 0, 293533860, 0, 0, 0, 10754236294, 0, 0, 0, 0, 0,
    281912136, 0, 1302042360, 0, 0, 0, 15959674, 0, 0, 0, 0, 0, 348920569, 770496567, 570806978,
    0, 0, 0, 2731255740, 1453849655, 574388801, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1004096457, 981394637, 1431577823, 0, 0, 0, 3037814991, 4471841464, 5884951720, 0, 0, 0, 13534255775, 0, 0,
    0, 0, 0, 1198398024, 892783421, 1265949800, 0, 0, 0, 1149326592, 382999882, 667868893, 0, 0, 0,
    2841905199, 121971639, 944233925, 0, 0, 0, 6339052561, 1955852811, 169236407, 0, 0, 0, 3238884360, 6703467, 2576565368,
    0, 0, 0, 2199027171, 0, 0, 0, 0, 0, 560035519, 218366157, 0, 0, 0, 0,
    13787451828, 0, 0, 0, 0, 0, 5318091709, 0, 0, 0, 0, 0, 1045849509, 315307016, 896395843,
    0, 0, 0, 2512987250, 0, 0, 0, 0, 0, 403720039, 0, 0, 0, 0, 0,
    1434073347, 1778847609, 804635410, 0, 0, 0, 0, 452908032, 0, 0, 0, 0, 1574352792, 265027856, 593214786,
    0, 0, 0, 0, 947908453, 486498744, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    694634016, 0, 2229082731, 0, 0, 0, 74047648, 0, 0, 0, 0, 0, 2520211255, 35400361, 984530216,
    0, 0, 0, 455455523, 390502987, 390502987, 0, 0, 0, 41204695, 402137267, 0, 0, 0, 0,
    1228952429, 0, 1408517933, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3370746051, 819003640, 155680388,
    0, 0, 0, 585212154, 643481093, 911879245, 0, 0, 0, 146628525, 9015206, 1590911796, 0, 0, 0,
    1038138130, 700903699, 611291931, 0, 0, 0, 705731041, 0, 0, 0, 0, 0, 1662366135, 0, 0,
    0, 0, 0, 0, 1309076807, 3253849728, 0, 0, 0, 7232656373, 0, 0, 0, 0, 0,
    3204427258, 0, 0, 0, 0, 0, 0, 1612218946, 2121180835, 0, 0, 0, 187647078, 417612398, 566032244,
    0, 0, 0, 359256471, 0, 655954400, 0, 0, 0, 0, 1281414722, 442000305, 0, 0, 0,
    1897032692, 0, 343965278, 0, 0, 0, 2013565723, 897824090, 1654231104, 0, 0, 0, 49151342, 226828177, 0,
    0, 0, 0, 2316770268, 0, 0, 0, 0, 0, 12052557119, 4636236182, 6385300081, 0, 0, 0,
    1074121034, 1265781858, 46492877, 0, 0, 0, 2537590668, 2047643151, 5178410845, 0, 0, 0, 551844918, 417033039, 0,
    0, 0, 0, 1408421390, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1623745512, 468509662, 302287266, 0, 0, 0, 1812768202, 2019281768, 0, 0, 0, 0, 5327350565, 0, 0,
    0, 0, 0, 1656397533, 0, 0, 0, 0, 0, 0, 755617239, 315259226, 0, 0, 0,
    758203784, 1141678563, 0, 0, 0, 0, 387132299, 0, 0, 0, 0, 0, 295375509, 3463496246, 10722398870,
    0, 0, 0, 1049421585, 0, 0, 0, 0, 0, 2278517229, 798908636, 0, 0, 0, 0,
    1589604594, 3239400387, 5824567932, 0, 0, 0, 325102977, 3321179013, 4235353669, 0, 0, 0, 706107622, 2555000077, 124796843,
    0, 0, 0, 778856702, 0, 0, 0, 0, 0, 34374173, 0, 701832601, 0, 0, 0,
    1114418108, 0, 907066977, 0, 0, 0, 1830787157, 1898401538, 0, 0, 0, 0, 1950720068, 0, 0,
    0, 0, 0, 10735445760, 0, 2965287340, 0, 0, 0, 4283550541, 1252359848, 1252359848, 0, 0, 0,
    0, 3647868146, 2726931600, 0, 0, 0, 8147260732, 0, 0, 0, 0, 0, 1027114054, 0, 172127968,
    0, 0, 0, 570494348, 0, 0, 0, 0, 0, 2807088198, 0, 0, 0, 0, 0,
    990726948, 3018602043, 3904586821, 0, 0, 0, 7534061692, 0, 0, 0, 0, 0, 2801330004, 0, 31346913,
    0, 0, 0, 11692776172, 0, 0, 0, 0, 0, 2250087708, 0, 0, 0, 0, 0,
    8069405118, 1022953766, 130736566, 0, 0, 0, 2680498810, 1152297088, 1503947368, 0, 0, 0, 402638477, 465329431, 0,
    0, 0, 0, 7019050581, 0, 0, 0, 0, 0, 1072464884, 0, 0, 0, 0, 0,
    184479746, 0, 0, 0, 0, 0, 0, 0, 678070049, 0, 0, 0, 0, 7428590030, 236578570,
    0, 0, 0, 3225502470, 0, 0, 0, 0, 0, 3417743991, 0, 168819859, 0, 0, 0,
    2062903581, 0, 0, 0, 0, 0, 1306145801, 135035592, 287429308, 0, 0, 0, 3311117033, 1531889001, 1308447668,
    0, 0, 0, 1538707107, 2784016999, 4710735034, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    3393346417, 69062902, 2215549514, 0, 0, 0, 3706495292, 2918427693, 3866070985, 0, 0, 0, 1332558087, 4858495917, 21138950896,
    0, 0, 0, 4609561225, 0, 0, 0, 0, 0, 3217872069, 0, 0, 0, 0, 0,
    2248288674, 0, 0, 0, 0, 0, 5514044172, 0, 0, 0, 0, 0, 4650830759, 0, 0,
    0, 0, 0, 2765496490, 336665762, 75567191, 0, 0, 0, 1246732816, 0, 15645326663, 0, 0, 0,
    5376039305, 0, 0, 0, 0, 0, 6581275180, 0, 0, 0, 0, 0, 4239242038, 0, 0,
    0, 0, 0, 3795061488, 0, 0, 0, 0, 0, 5065519466, 1121464448, 2421247351, 0, 0, 0,
    14095369, 198811174, 0, 0, 0, 0, 6732910341, 0, 0, 0, 0, 0, 7866707290, 0, 0,
    0, 0, 0, 678089798, 0, 380935519, 0, 0, 0, 2927270529, 1108594034, 350232430, 0, 0, 0,
    2470860982, 0, 0, 0, 0, 0, 0, 621889696, 420085563, 0, 0, 0, 6400737755, 2875170473, 0,
    0, 0, 0, 9225271799, 0, 0, 0, 0, 0, 1939822484, 0, 0, 0, 0, 0,
    9607216406, 0, 0, 0, 0, 0, 2896947341, 0, 1714570736, 0, 0, 0, 7975923146, 901136082, 0,
    0, 0, 0, 1309918166, 0, 136405868, 0, 0, 0, 2594746595, 300483257, 0, 0, 0, 0,
    0, 3721942835, 5025784677, 0, 0, 0, 1356605310, 948048516, 1952144423, 0, 0, 0, 5022469681, 0, 0,
    0, 0, 0, 9422127016, 923709850, 2368297204, 0, 0, 0, 4258153200, 0, 184741714, 0, 0, 0,
    45943010, 0, 282891227, 0, 0, 0, 525157517, 1655418854, 1679078895, 0, 0, 0, 3706580790, 0, 0,
    0, 0, 0, 6308184297, 0, 0, 0, 0, 0, 788146635, 0, 0, 0, 0, 0,
    2451393945, 0, 0, 0, 0, 0, 0, 634268448, 582814815, 0, 0, 0, 1552552938, 0, 616955456,
    0, 0, 0, 348131311, 0, 0, 0, 0, 0, 3762343195, 6092415558, 3487674405, 0, 0, 0,
    5904343422, 0, 0, 0, 0, 0, 3209588636, 0, 0, 0, 0, 0, 55567036, 1151914367, 1576832635,
    0, 0, 0, 3194980067, 3833645337, 0, 0, 0, 0, 4409625003, 6058715509, 3631872733, 0, 0, 0,
    2236991013, 0, 0, 0, 0, 0, 731798530, 1772105703, 1515467372, 0, 0, 0, 1805757046, 0, 0,
    0, 0, 0, 2719772489, 0, 0, 0, 0, 0, 65114903, 511872902, 1868980227, 0, 0, 0,
    4186700453, 783874617, 161635711, 0, 0, 0, 7993747212, 0, 0, 0, 0, 0, 388704266, 1198354387, 0,
    0, 0, 0, 88954464, 0, 0, 0, 0, 0, 0, 185585869, 608251260, 0, 0, 0,
    0, 399046535, 79217803, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1551808238, 2619623487,
    0, 0, 0, 7432036705, 0, 0, 0, 0, 0, 2039295429, 7462717129, 5950355384, 0, 0, 0,
    1373705581, 0, 1671859523, 0, 0, 0, 1830244673, 0, 0, 0, 0, 0, 1542905152, 0, 0,
    0, 0, 0, 2702458887, 0, 1092914315, 0, 0, 0, 1253700369, 1141133333, 884497762, 0, 0, 0,
    2976137358, 0, 0, 0, 0, 0, 10447537321, 0, 0, 0, 0, 0, 1580757755, 2773611814, 0,
    0, 0, 0, 3911698400, 1369195376, 5108618123, 0, 0, 0, 4517782806, 5109427368, 5474565863, 0, 0, 0,
    364540431, 1666902102, 1155532577, 0, 0, 0, 471204325, 9906886233, 8042620978, 0, 0, 0, 16129341, 3268045451, 606359024,
    0, 0, 0, 98030065, 774813875, 950412037, 0, 0, 0, 4815587585, 0, 0, 0, 0, 0,
    0, 2133119626, 4331233453, 0, 0, 0, 411806238, 1073283983, 1579945685, 0, 0, 0, 2520359240, 1398226142, 2202144934,
    0, 0, 0, 1163423232, 0, 0, 0, 0, 0, 3600282484, 4358721989, 5454190945, 0, 0, 0,
    3389449037, 0, 0, 0, 0, 0, 454225343, 1892820003, 2539935726, 0, 0, 0, 0, 4475326301, 6360358614,
    0, 0, 0, 3044492649, 1668161834, 0, 0, 0, 0, 1305922866, 917835769, 418100579, 0, 0, 0,
    615965402, 2977254891, 4218914635, 0, 0, 0, 9962580772, 0, 0, 0, 0, 0, 5016295929, 0, 0,
    0, 0, 0, 2364778498, 0, 0, 0, 0, 0, 2891636208, 0, 2531916349, 0, 0, 0,
    2025469301, 1112891583, 615254277, 0, 0, 0, 3303157044, 4839734196, 5690891477, 0, 0, 0, 3279558459, 4176273724, 115464255,
    0, 0, 0, 1309678872, 227245276, 688050887, 0, 0, 0, 3062140056, 0, 0, 0, 0, 0,
    330552763, 51043093, 2426546859, 0, 0, 0, 7059904347, 0, 0, 0, 0, 0, 8224650505, 0, 0,
    0, 0, 0, 5853238148, 0, 0, 0, 0, 0, 929294558, 1546275903, 963703104, 0, 0, 0,
    1527191597, 485783564, 0, 0, 0, 0, 4670289756, 0, 0, 0, 0, 0, 8982246307, 0, 0,
    0, 0, 0, 0, 838540728, 648405884, 0, 0, 0, 7082010824, 0, 0, 0, 0, 0,
    2093424385, 4537793620, 5055010640, 0, 0, 0, 1087416659, 3835618973, 1134225325, 0, 0, 0, 422363675, 941516274, 76079380,
    0, 0, 0, 129480113, 0, 388867527, 0, 0, 0, 5598225497, 0, 2883377393, 0, 0, 0,
    193950671, 0, 575022077, 0, 0, 0, 8462647567, 0, 0, 0, 0, 0, 454424297, 0, 779802206,
    0, 0, 0, 2956715399, 2804025182, 548961814, 0, 0, 0, 599862396, 1499222001, 0, 0, 0, 0,
    4485580579, 0, 0, 0, 0, 0, 0, 782843489, 4893522923, 0, 0, 0, 0, 3072529416, 2332737292,
    0, 0, 0, 6600114103, 0, 0, 0, 0, 0, 22687857, 101196939, 0, 0, 0, 0,
    3873882842, 1704670819, 0, 0, 0, 0, 1973648047, 518011768, 0, 0, 0, 0, 9148115376, 332847605, 0,
    0, 0, 0, 3745401881, 0, 0, 0, 0, 0, 0, 927401957, 1975517354, 0, 0, 0,
    3100414463, 0, 0, 0, 0, 0, 1012569683, 1074556146, 21591635, 0, 0, 0, 0, 5717873765, 3428498993,
    0, 0, 0, 3269833936, 0, 0, 0, 0, 0, 907304267, 0, 0, 0, 0, 0,
    5655244785, 0, 0, 0, 0, 0, 9398180808, 0, 0, 0, 0, 0, 477506069, 1911674138, 3237206090,
    0, 0, 0, 1104014246, 2336751344, 3147313687, 0, 0, 0, 5596959327, 0, 0, 0, 0, 0,
    1903140553, 0, 0, 0, 0, 0, 901949950, 1384252391, 2698567689, 0, 0, 0, 670334763, 874782687, 1922400611,
    0, 0, 0, 4040625808, 0, 0, 0, 0, 0, 5816484299, 0, 0, 0, 0, 0,
    1326802093, 754875892, 0, 0, 0, 0, 6652809346, 0, 0, 0, 0, 0, 343790134, 0, 700028892,
    0, 0, 0, 319089223, 1146564430, 1211881282, 0, 0, 0, 2146863037, 0, 0, 0, 0, 0,
    4556192088, 405679535, 1817118891, 0, 0, 0, 2381292726, 0, 202604714, 0, 0, 0, 39319740, 0, 425157914,
    0, 0, 0, 2161151703, 0, 0, 0, 0, 0, 3904613222, 0, 0, 0, 0, 0,
    4953244180, 0, 0, 0, 0, 0, 5491170645, 0, 0, 0, 0, 0, 9784878008, 0, 0,
    0, 0, 0, 7732214960, 0, 0, 0, 0, 0, 2147260445, 1206124970, 0, 0, 0, 0,
    0, 148677679, 40938927, 0, 0, 0, 1931951181, 0, 0, 0, 0, 0, 6555895114, 4047982332, 1649789891,
    0, 0, 0, 3345262617, 0, 0, 0, 0, 0, 12607200699, 0, 0, 0, 0, 0,
    4029406752, 0, 0, 0, 0, 0, 17082669, 0, 0, 0, 0, 0, 4432669251, 9635640961, 8085038287,
    0, 0, 0, 2500726536, 0, 0, 0, 0, 0, 1262672268, 2467783205, 348318686, 0, 0, 0,
    3206389404, 7443420556, 6972332093, 0, 0, 0, 10713375205, 0, 0, 0, 0, 0, 1429370079, 740493442, 1098184714,
    0, 0, 0, 1859836640, 2596984537, 0, 0, 0, 0, 0, 704033298, 826738027, 0, 0, 0,
    336471540, 1679304613, 3634852936, 0, 0, 0, 7897298653, 4673918147, 1971839071, 0, 0, 0, 1425192385, 0, 577062831,
    0, 0, 0, 982155722, 1462744131, 0, 0, 0, 0, 2907390760, 0, 9434387202, 0, 0, 0,
    790064408, 6026033728, 624111801, 0, 0, 0, 1368918752, 5203170399, 0, 0, 0, 0, 2087385203, 341491308, 1376993263,
    0, 0, 0, 7058294742, 2287325115, 0, 0, 0, 0, 822972655, 3911631082, 1097874379, 0, 0, 0,
    66602007, 179725254, 465292669, 0, 0, 0, 998511626, 0, 869411481, 0, 0, 0, 5169897256, 0, 0,
    0, 0, 0, 1675597492, 950494814, 558275204, 0, 0, 0, 1499908471, 641763466, 1140415876, 0, 0, 0,
    312996791, 144727829, 0, 0, 0, 0, 525169408, 0, 3595489261, 0, 0, 0, 299353934, 2025273490, 0,
    0, 0, 0, 1737194071, 364294324, 71410345, 0, 0, 0, 3482408959, 3572307066, 2158774332, 0, 0, 0,
    1594537268, 1690097618, 647159200, 0, 0, 0, 754152474, 194898202, 45342295, 0, 0, 0, 3736800760, 381409298, 0,
    0, 0, 0, 2029121322, 4620101678, 2649113741, 0, 0, 0, 3904180205, 3021732607, 13126562404, 0, 0, 0,
    7006806079, 0, 0, 0, 0, 0, 6822711729, 997671213, 6826521063, 0, 0, 0, 21765105824, 0, 0,
    0, 0, 0, 3669426921, 15772170120, 0, 0, 0, 0, 1712665615, 13551731714, 0, 0, 0, 0,
    2682929228, 6687517374, 3659376983, 0, 0, 0, 0, 6997528704, 6821192197, 0, 0, 0, 9663634055, 3761885771, 1259809221,
    0, 0, 0, 1354684372, 0, 1031116758, 0, 0, 0, 649017546, 0, 0, 0, 0, 0,
    646037836, 3069149846, 0, 0, 0, 0, 2673340876, 2284596286, 3946225906, 0, 0, 0, 1059236098, 2146752253, 0,
    0, 0, 0, 3034816392, 1657763545, 534914980, 0, 0, 0, 1096726987, 1943355881, 0, 0, 0, 0,
    272222362, 602336227, 0, 0, 0, 0, 683292612, 473790624, 492748413, 0, 0, 0, 1414674445, 157008874, 2205391323,
    0, 0, 0, 4255812135, 0, 9461901137, 0, 0, 0, 3088645018, 1294548860, 2333433195, 0, 0, 0,
    8146161783, 3839448092, 0, 0, 0, 0, 2288221284, 0, 4987849467, 0, 0, 0, 4876266220, 5745534432, 3732972562,
    0, 0, 0, 3912820260, 3737631288, 3921659288, 0, 0, 0, 876191449, 3818204053, 3373103106, 0, 0, 0,
    2079363929, 0, 6283002516, 0, 0, 0, 126274743, 0, 125636590, 0, 0, 0, 274871833, 787522344, 4191100433,
    0, 0, 0, 1190838545, 4644441693, 0, 0, 0, 0, 1271614567, 610504573, 1616727398, 0, 0, 0,
    2776405664, 0, 1425707248, 0, 0, 0, 3076375538, 0, 0, 0, 0, 0, 1220750312, 5257929, 474636375,
    0, 0, 0, 7163127777, 17287502, 18869603846, 0, 0, 0, 5977772410, 4422079635, 4107283661, 0, 0, 0,
    1689597265, 1284066725, 4016501863, 0, 0, 0, 934980986, 0, 15936842557, 0, 0, 0, 3288874432, 0, 1415155650,
    0, 0, 0, 6256234057, 0, 0, 0, 0, 0, 12250355870, 0, 6075350745, 0, 0, 0,
    3863027353, 4357244284, 0, 0, 0, 0, 5867532783, 12055711126, 2943743453, 0, 0, 0, 10971995144, 18593149104, 0,
    0, 0, 0, 7994656332, 0, 7859560020, 0, 0, 0, 633903056, 0, 1055755849, 0, 0, 0,
    1063924170, 3385362155, 796840642, 0, 0, 0, 449085369, 0, 2565378387, 0, 0, 0, 931933226, 0, 2271488425,
    0, 0, 0, 534547788, 1930124730, 0, 0, 0, 0, 6319127662, 2975470652, 3939133390, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114794486, 204455991,
    0, 0, 0, 3309058914, 4689134764, 909577203, 0, 0, 0, 9757676750, 3952846955, 4617015383, 0, 0, 0,
    8568751721, 143831211, 3470327014, 0, 0, 0, 285315230, 7486196507, 3617807526, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 5750116777, 9385156853, 6614200944, 0, 0, 0, 3474548923, 0, 1458639715, 0, 0, 0,
    2965726821, 3573590624, 6399362719, 0, 0, 0, 7254139066, 4787183591, 2623883603, 0, 0, 0, 320645016, 0, 348213837,
    0, 0, 0, 0, 370070114, 3399101745, 0, 0, 0, 577385683, 1151584854, 0, 0, 0, 0,
    2641903241, 0, 5508719688, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1165336951, 938769361, 1589929858,
    0, 0, 0, 308362206, 182771995, 591398188, 0, 0, 0, 693255458, 0, 7441596030, 0, 0, 0,
    3088958482, 0, 3659004547, 0, 0, 0, 600564801, 0, 16422954528, 0, 0, 0, 10357754378, 0, 7031854633,
    0, 0, 0, 6124006134, 7276618028, 10604677893, 0, 0, 0, 0, 22491098306, 3953142229, 0, 0, 0,
    4194772422, 1959009022, 0, 0, 0, 0, 6152397890, 8239139003, 0, 0, 0, 0, 4156558412, 5028427870, 0,
    0, 0, 0, 12178297229, 0, 1169619682, 0, 0, 0, 483374637, 2698136035, 0, 0, 0, 0,
    1989376952, 0, 4353465481, 0, 0, 0, 369888480, 6631094895, 1888195945, 0, 0, 0, 1730511647, 248158909, 227753582,
    0, 0, 0, 239671870, 1640332282, 275723191, 0, 0, 0, 1586063392, 0, 702580786, 0, 0, 0,
    847619327, 298259969, 0, 0, 0, 0, 921856924, 696030235, 0, 0, 0, 0, 1716048528, 2090379434, 1967912615,
    0, 0, 0, 354003683, 16597989992, 1199049935, 0, 0, 0, 3645274371, 3245586449, 5534053687, 0, 0, 0,
    6779146687, 491596404, 2974625230, 0, 0, 0, 2564897406, 7225843778, 0, 0, 0, 0, 1159961688, 4681531427, 0,
    0, 0, 0, 2984308523, 12082128222, 0, 0, 0, 0, 7219609181, 6885710294, 5111940525, 0, 0, 0,
    5000375785, 33071940170, 0, 0, 0, 0, 1387402421, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1318608679, 0, 0, 0, 0, 0,
    1480140516, 0, 0, 0, 0, 0, 1026097268, 0, 0, 0, 0, 0, 967867520, 0, 0,
    0, 0, 0, 3365972235, 0, 0, 0, 0, 0, 6862024144, 0, 0, 0, 0, 0,
    2336355258, 2913779024, 0, 0, 0, 0, 2342097483, 0, 2395297122, 0, 0, 0, 1986526445, 10772602683, 5992450604,
    0, 0, 0, 1991194297, 0, 0, 0, 0, 0, 2037312825, 0, 0, 0, 0, 0,
    5035430187, 0, 0, 0, 0, 0, 3058896439, 3269095482, 0, 0, 0, 0, 3215169587, 0, 0,
    0, 0, 0, 1717695115, 81470423, 541853254, 0, 0, 0, 659009322, 0, 163980550, 0, 0, 0,
    1355567423, 0, 1069887002, 0, 0, 0, 1660380583, 210527347, 474821804, 0, 0, 0, 2778841621, 0, 0,
    0, 0, 0, 6504651027, 0, 0, 0, 0, 0, 0, 696235540, 66743662, 0, 0, 0,
    2214475324, 0, 0, 0, 0, 0, 2518984953, 0, 0, 0, 0, 0, 2338948042, 0, 98981010,
    0, 0, 0, 4652908458, 0, 0, 0, 0, 0, 4567026448, 0, 0, 0, 0, 0,
    710052176, 2835163297, 116633295, 0, 0, 0, 0, 1156774662, 558022688, 0, 0, 0, 1455662019, 307152510, 857532697,
    0, 0, 0, 1775651964, 0, 2330175282, 0, 0, 0, 7514234333, 0, 0, 0, 0, 0,
    4311273948, 0, 0, 0, 0, 0, 2419350394, 367315626, 1841833798, 0, 0, 0, 750943093, 1647299567, 0,
    0, 0, 0, 5397007047, 2094377557, 770097433, 0, 0, 0, 10926500946, 0, 0, 0, 0, 0,
    71178925, 631078638, 1190060126, 0, 0, 0, 6463054618, 0, 0, 0, 0, 0, 3174886192, 0, 0,
    0, 0, 0, 5105117698, 0, 0, 0, 0, 0, 282686271, 0, 2604997088, 0, 0, 0,
    9674009733, 0, 0, 0, 0, 0, 1000142272, 1259153614, 1782037355, 0, 0, 0, 3859711666, 0, 0,
    0, 0, 0, 6522259985, 0, 0, 0, 0, 0, 2951023271, 88271846, 0, 0, 0, 0,
    2025204475, 0, 0, 0, 0, 0, 4292893854, 0, 0, 0, 0, 0, 6393209308, 0, 0,
    0, 0, 0, 744455877, 0, 0, 0, 0, 0, 26041425, 1515148046, 1034243007, 0, 0, 0,
    1902834562, 1017939345, 0, 0, 0, 0, 4764386106, 2624621801, 1694209421, 0, 0, 0, 270662131, 777610438, 0,
    0, 0, 0, 2356579784, 0, 0, 0, 0, 0, 2334248126, 0, 0, 0, 0, 0,
    9096594194, 0, 0, 0, 0, 0, 5058316383, 2982894424, 1425600314, 0, 0, 0, 299579179, 0, 0,
    0, 0, 0, 0, 1777828420, 2521278684, 0, 0, 0, 0, 1914918766, 2511837004, 0, 0, 0,
    0, 2382784233, 2752422162, 0, 0, 0, 0, 3827164203, 4527581728, 0, 0, 0, 3004186716, 0, 0,
    0, 0, 0, 5393669695, 0, 0, 0, 0, 0, 8228760460, 0, 0, 0, 0, 0,
    3129822709, 0, 0, 0, 0, 0, 1034549496, 208347657, 456123537, 0, 0, 0, 396376909, 3293570980, 3571948628,
    0, 0, 0, 3988345258, 0, 0, 0, 0, 0, 1864977037, 817186521, 2800760756, 0, 0, 0,
    3052939366, 2058152764, 1055231573, 0, 0, 0, 1537085975, 3189749684, 4174092751, 0, 0, 0, 3535558713, 0, 420006817,
    0, 0, 0, 3534945342, 52880583, 3634066136, 0, 0, 0, 3533208067, 1972814058, 3886615028, 0, 0, 0,
    1127591801, 1211836877, 0, 0, 0, 0, 4996591582, 0, 0, 0, 0, 0, 1761822807, 0, 622577391,
    0, 0, 0, 3096477546, 0, 0, 0, 0, 0, 4702393339, 0, 0, 0, 0, 0,
    5800209300, 0, 0, 0, 0, 0, 3133233231, 1499784066, 1499784066, 0, 0, 0, 16202329, 2566882419, 2726607168,
    0, 0, 0, 724096559, 695607320, 0, 0, 0, 0, 1605872092, 5521871346, 3500383781, 0, 0, 0,
    2039449149, 0, 0, 0, 0, 0, 2754511790, 0, 0, 0, 0, 0, 2630406004, 0, 0,
    0, 0, 0, 0, 60740437, 1123840043, 0, 0, 0, 0, 6131137364, 5193096534, 0, 0, 0,
    3008935913, 0, 0, 0, 0, 0, 4580221195, 5669947880, 5652106630, 0, 0, 0, 2034188428, 3710392967, 3044530341,
    0, 0, 0, 2893060395, 5250395818, 6492564631, 0, 0, 0, 6770620109, 3756651761, 5566543995, 0, 0, 0,
    6249232644, 0, 0, 0, 0, 0, 555328809, 0, 2642988132, 0, 0, 0, 432562542, 1635715755, 289321276,
    0, 0, 0, 1014415138, 0, 613117452, 0, 0, 0, 4283248213, 236740959, 1153085003, 0, 0, 0,
    832396218, 2171151560, 0, 0, 0, 0, 5954379968, 0, 0, 0, 0, 0, 2323176126, 0, 0,
    0, 0, 0, 0, 1753771505, 1753771505, 0, 0, 0, 0, 1506876241, 501540031, 0, 0, 0,
    6010768842, 668774158, 1261710312, 0, 0, 0, 1749379717, 0, 222849837, 0, 0, 0, 2147884079, 0, 0,
    0, 0, 0, 4925456189, 0, 0, 0, 0, 0, 5411095807, 0, 0, 0, 0, 0,
    2280700573, 1214202215, 1232235281, 0, 0, 0, 0, 2749928285, 1549322476, 0, 0, 0, 3894130920, 0, 0,
    0, 0, 0, 290129208, 916654405, 916654405, 0, 0, 0, 8778129992, 13707598262, 5285121006, 0, 0, 0,
    1891797396, 5842464660, 0, 0, 0, 0, 2360616454, 6322992173, 9435617009, 0, 0, 0, 1127325911, 2077848147, 6113927144,
    0, 0, 0, 1201296539, 0, 0, 0, 0, 0, 14956727734, 0, 0, 0, 0, 0,
    24623407761, 0, 0, 0, 0, 0, 14298134107, 3883672106, 3269887281, 0, 0, 0, 418525678, 0, 11570023581,
    0, 0, 0, 2745455572, 0, 0, 0, 0, 0, 15380354972, 2632686384, 6162618667, 0, 0, 0,
    7148623983, 1966159429, 0, 0, 0, 0, 21189498820, 1712012859, 2893494915, 0, 0, 0, 11102828398, 1411292156, 2942024426,
    0, 0, 0, 0, 1924629599, 1234980498, 0, 0, 0, 9289408936, 9435172407, 484004340, 0, 0, 0,
    14062242624, 1802681268, 4707384582, 0, 0, 0, 13290119386, 0, 0, 0, 0, 0, 3249343945, 2432556172, 2115907548,
    0, 0, 0, 3660570336, 2671339222, 8785155138, 0, 0, 0, 28519486438, 0, 0, 0, 0, 0,
    17344183226, 0, 0, 0, 0, 0, 4515088434, 0, 1157953461, 0, 0, 0, 6022368848, 1764425485, 650595392,
    0, 0, 0, 0, 0, 8196196241, 0, 0, 0, 1017246030, 202147481, 1984781726, 0, 0, 0,
    7734205951, 1200744704, 2836840966, 0, 0, 0, 13373437837, 7821577032, 2586702678, 0, 0, 0, 1644220081, 793710834, 0,
    0, 0, 0, 16877398679, 0, 0, 0, 0, 0, 7975886349, 9104292811, 6475979905, 0, 0, 0,
    3233290569, 0, 6195450847, 0, 0, 0, 6347371351, 6175682318, 2189227879, 0, 0, 0, 3099660515, 1246574481, 8927528978,
    0, 0, 0, 833594028, 0, 5610514548, 0, 0, 0, 5496680754, 1494887283, 0, 0, 0, 0,
    2635168425, 0, 0, 0, 0, 0, 918000714, 0, 0, 0, 0, 0, 5802484458, 5659446406, 0,
    0, 0, 0, 5627488230, 9175132895, 4973219185, 0, 0, 0, 12557442899, 595178235, 0, 0, 0, 0,
    5498039573, 1792387965, 5078588956, 0, 0, 0, 2450865101, 15690031430, 0, 0, 0, 0, 3194090893, 5618939967, 6695635183,
    0, 0, 0, 4230832459, 0, 7919419561, 0, 0, 0, 9394674255, 55893916, 570629461, 0, 0, 0,
    13765938333, 920289345, 5981456162, 0, 0, 0, 2928041432, 2103692012, 4480528032, 0, 0, 0, 7561097845, 0, 6165928958,
    0, 0, 0, 13050149742, 215319798, 7202947274, 0, 0, 0, 4208803266, 992232381, 0, 0, 0, 0,
    7712447279, 930323102, 1676526406, 0, 0, 0, 13052781471, 0, 9007563809, 0, 0, 0, 13816896598, 17626242149, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 14619125549, 0, 2980975963, 0, 0, 0,
    3471418203, 0, 0, 0, 0, 0, 4880965676, 2376589777, 0, 0, 0, 0, 12911529440, 0, 1357928075,
    0, 0, 0, 20683465821, 0, 0, 0, 0, 0, 551519483, 225605864, 2512946779, 0, 0, 0,
    1156762123, 4574515931, 0, 0, 0, 0, 0, 950783093, 2260906955, 0, 0, 0, 3495218825, 6457277261, 6677268098,
    0, 0, 0, 5312853989, 2341566471, 3113232119, 0, 0, 0, 0, 10536215973, 8838832704, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12037828366, 6541511316, 4792848760,
    0, 0, 0, 6897374947, 0, 7545873327, 0, 0, 0, 20047375859, 2914462756, 1858977089, 0, 0, 0,
    8132074242, 6612056685, 10722187642, 0, 0, 0, 3223527503, 5419579351, 0, 0, 0, 0, 491277332, 0, 5816459500,
    0, 0, 0, 5042156581, 0, 0, 0, 0, 0, 4036803740, 0, 0, 0, 0, 0,
    166493013, 0, 1551950680, 0, 0, 0, 13299244516, 4209983036, 0, 0, 0, 0, 21636592067, 0, 0,
    0, 0, 0, 12861249963, 556809548, 1860344190, 0, 0, 0, 7684485709, 422793336, 0, 0, 0, 0,
    2221965799, 5229468905, 4526518315, 0, 0, 0, 3839038777, 816428221, 0, 0, 0, 0, 49994536764, 0, 0,
    0, 0, 0, 419679208, 11944940657, 5263232499, 0, 0, 0, 15531036099, 2654145520, 2820833920, 0, 0, 0,
    0, 2994300030, 2172471542, 0, 0, 0, 4446112023, 3167155360, 18202572613, 0, 0, 0, 4636725919, 3756263362, 6854199716,
    0, 0, 0, 4756292302, 0, 1849818026, 0, 0, 0, 6029485758, 0, 7879923256, 0, 0, 0,
    17869533566, 0, 0, 0, 0, 0, 18201448344, 0, 0, 0, 0, 0, 56641667, 6484384940, 6066624829,
    0, 0, 0, 6879483462, 0, 0, 0, 0, 0, 51432990988, 12555266644, 0, 0, 0, 0,
    3351491686, 0, 4042647029, 0, 0, 0, 2902482032, 9094611277, 15374174770, 0, 0, 0,
]

if __name__ == "__main__":
    print(json.dumps({"interval": [verify_moment_lower(), "-1/2"]}))

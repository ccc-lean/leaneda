module fir4_sched_tb;
  logic clk = 0;
  logic rst;
  logic rst_t;
  logic [8-1:0] c0;
  logic [8-1:0] c1;
  logic [8-1:0] c2;
  logic [8-1:0] c3;
  logic [8-1:0] x0;
  logic [8-1:0] x1;
  logic [8-1:0] x2;
  logic [8-1:0] x3;
  logic [8-1:0] y;
  logic [8-1:0] t_c0;
  logic [8-1:0] t_c1;
  logic [8-1:0] t_c2;
  logic [8-1:0] t_c3;
  logic [8-1:0] t_x0;
  logic [8-1:0] t_x1;
  logic [8-1:0] t_x2;
  logic [8-1:0] t_x3;
  logic [8-1:0] t_e_y;
  leaneda_examples_fir4_sched dut (.clk(clk), .rst(rst), .c0(c0), .c1(c1), .c2(c2), .c3(c3), .x0(x0), .x1(x1), .x2(x2), .x3(x3), .y(y));
  always #5 clk = ~clk;
  integer tb_fd;
  integer tb_code;
  integer tb_k;
  integer tb_errs;
  logic tb_ok;
  initial begin
    tb_fd = $fopen("fir4_sched.vectors", "r");
    if (tb_fd == 0) begin $display("VECTORS FAIL: cannot open vectors"); $finish; end
    tb_k = 0; tb_errs = 0; rst = 1; 
    while (!$feof(tb_fd)) begin
      @(negedge clk);
      tb_code = $fscanf(tb_fd, "%h %h %h %h %h %h %h %h %h %h", rst_t, t_c0, t_c1, t_c2, t_c3, t_x0, t_x1, t_x2, t_x3, t_e_y);
      if (tb_code == 10) begin
    rst = rst_t;
    c0 = t_c0;
    c1 = t_c1;
    c2 = t_c2;
    c3 = t_c3;
    x0 = t_x0;
    x1 = t_x1;
    x2 = t_x2;
    x3 = t_x3;
      #1;
      tb_ok = (tb_k >= 1);
          if (tb_ok && y !== t_e_y) begin $display("MISMATCH y k=%0d got=%h exp=%h", tb_k, y, t_e_y); tb_errs = tb_errs + 1; end
      tb_k = tb_k + 1;
      end
    end
    if (tb_errs == 0) $display("VECTORS PASS %0d cycles", tb_k);
    else $display("VECTORS FAIL %0d mismatches", tb_errs);
    $finish;
  end
endmodule

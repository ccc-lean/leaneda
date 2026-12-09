module toggle_fsm_ref (
  input wire clk,
  input wire rst,
  input wire [1-1:0] start,
  input wire [1-1:0] stop,
  output wire [1-1:0] run
);
  reg [1-1:0] s;
  always @(posedge clk) begin
    if (rst) s <= 1'd0;
    else if (1'b1) s <= w__5;
  end
  assign run = s;
  wire [1-1:0] w__0;
  assign w__0 = s == 1'd1;
  wire [1-1:0] w__1;
  assign w__1 = stop ? 1'd0 : 1'd1;
  wire [1-1:0] w__2;
  assign w__2 = s == 1'd0;
  wire [1-1:0] w__3;
  assign w__3 = start ? 1'd1 : 1'd0;
  wire [1-1:0] w__4;
  assign w__4 = w__2 ? w__3 : s;
  wire [1-1:0] w__5;
  assign w__5 = w__0 ? w__1 : w__4;
endmodule
